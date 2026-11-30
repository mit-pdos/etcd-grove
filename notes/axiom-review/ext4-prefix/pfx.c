// pfx: workload for the ext4 visibility-vs-durability prefix measurement.
// Usage: pfx setup ROOT SC N R KMAX         (before the log: dirs, b/ targets, rec; all synced)
//        pfx run   ROOT SC N R KMAX CPUB SYNCFS_US GAP_US DMNAME OUT
// SC: unlink | rename | rmdir | create (control) | samedir (control) | oracle (unlink + rec write)
// B thread (comm pfxB, pinned to CPUB): per round r does op on b/y_r (rmdir: b/d_r; rename -> b/z_r;
//   create: creates b/y_r). A thread i (comm pfxA, any CPU but CPUB): repeatedly create(ai/x_r_k)
//   (samedir: b/x_i_r_k), then stat the B target, until it sees B returned (max KMAX per round).
//   oracle: if the stat says "B not done", pwrite '1' at rec[slot] and fdatasync(rec).
// syncfs thread: syncfs every SYNCFS_US. Marks "r<r>" in the dm-log-writes log after each B op.
// OUT: "B r beg end" and "A r i k cbeg cend sbeg send notdone" lines, CLOCK_MONOTONIC ns.
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <fcntl.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <time.h>
#include <errno.h>
#include <sys/stat.h>
#include <sys/ioctl.h>
#include <sys/prctl.h>
#include <linux/dm-ioctl.h>

static char *root, *sc, *dmname; static int N, R, KMAX, CPUB, SYNCUS, GAPUS;
static int same, oracle, isrmdir, isrename, iscreate;
static atomic_int round_no = -1, bdone = 0, nfinished = 0, stop = 0;
static int ctlfd = -1, recfd = -1;
typedef struct { int r, i, k; long cb, ce, sb, se; int nd; } arec;
static arec *alog; static atomic_long alen;
static long *bb, *be; static int tids[65];

static long now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1000000000L + t.tv_nsec; }
static void die(const char *m) { perror(m); exit(1); }
static void spin(long ns) { long t = now() + ns; while (now() < t) ; }

static void mark(const char *msg) {
  if (ctlfd < 0) return;
  char buf[16384]; memset(buf, 0, sizeof buf);
  struct dm_ioctl *io = (void *)buf;
  io->version[0] = DM_VERSION_MAJOR; io->version[1] = 0; io->version[2] = 0;
  io->data_size = sizeof buf; io->data_start = sizeof(struct dm_ioctl);
  strncpy(io->name, dmname, sizeof io->name - 1);
  struct dm_target_msg *tm = (void *)(buf + io->data_start);
  tm->sector = 0; strcpy(tm->message, msg);
  if (ioctl(ctlfd, DM_TARGET_MSG, io) < 0) die("DM_TARGET_MSG");
}

static void target(int r, char *p) {
  if (isrmdir) sprintf(p, "%s/b/d_%d", root, r); else sprintf(p, "%s/b/y_%d", root, r);
}
static long slot(int r, int i, int k) { return ((long)r * N + i) * KMAX + k; }

static void *bthr(void *_) {
  prctl(PR_SET_NAME, "pfxB"); tids[64] = gettid();
  cpu_set_t s; CPU_ZERO(&s); CPU_SET(CPUB, &s); if (sched_setaffinity(0, sizeof s, &s)) die("aff B");
  char p[512], q[512];
  for (int r = 0; r < R; r++) {
    atomic_store(&nfinished, 0); atomic_store(&bdone, 0);
    atomic_store(&round_no, r);
    spin(rand() % 300000);              // A threads get going first
    target(r, p);
    long t0 = now(); int rc;
    if (isrmdir) rc = rmdir(p);
    else if (isrename) { sprintf(q, "%s/b/z_%d", root, r); rc = rename(p, q); }
    else if (iscreate) { int fd = open(p, O_CREAT | O_EXCL | O_WRONLY, 0644); rc = fd < 0 ? -1 : close(fd); }
    else rc = unlink(p);
    long t1 = now();
    if (rc) die("B op");
    bb[r] = t0; be[r] = t1;
    atomic_store(&bdone, 1);
    char m[32]; sprintf(m, "mark r%d", r); mark(m);
    while (atomic_load(&nfinished) < N) ;
    atomic_store(&round_no, -1);
  }
  atomic_store(&stop, 1);
  return 0;
}

static void *athr(void *arg) {
  int i = (long)arg;
  prctl(PR_SET_NAME, "pfxA"); tids[i] = gettid();
  cpu_set_t s; CPU_ZERO(&s); for (int c = 0; c < CPU_SETSIZE && c < 64; c++) if (c != CPUB && c < sysconf(_SC_NPROCESSORS_ONLN)) CPU_SET(c, &s);
  if (sched_setaffinity(0, sizeof s, &s)) die("aff A");
  char p[512], t[512]; struct stat st; int last = -1;
  while (!atomic_load(&stop)) {
    int r = atomic_load(&round_no);
    if (r < 0 || r == last) continue;
    target(r, t);
    int k = 0, seen_done = 0;
    for (; k < KMAX; k++) {
      int bd = atomic_load(&bdone);
      if (same) sprintf(p, "%s/b/x_%d_%d_%d", root, i, r, k); else sprintf(p, "%s/a%d/x_%d_%d", root, i, r, k);
      long cb = now(); int fd = open(p, O_CREAT | O_EXCL | O_WRONLY, 0644); if (fd < 0) die("A create"); close(fd);
      long ce = now();
      int ex = stat(t, &st) == 0; long se = now();
      int nd = iscreate ? !ex : ex;       // B not yet visible
      if (oracle && nd) { if (pwrite(recfd, "1", 1, slot(r, i, k)) != 1) die("pwrite"); if (fdatasync(recfd)) die("fdatasync"); }
      long j = atomic_fetch_add(&alen, 1);
      alog[j] = (arec){r, i, k, cb, ce, ce, se, nd};
      if (bd) { seen_done = 1; break; }     // one create after B returned, then stop
      if (GAPUS) spin(GAPUS * 1000L);
    }
    (void)seen_done;
    last = r; atomic_fetch_add(&nfinished, 1);
  }
  return 0;
}

static void *sthr(void *_) {
  prctl(PR_SET_NAME, "pfxS");
  int fd = open(root, O_RDONLY | O_DIRECTORY); if (fd < 0) die("open root");
  while (!atomic_load(&stop)) { syncfs(fd); usleep(SYNCUS); }
  return 0;
}

static void fsyncpath(const char *p) { int fd = open(p, O_RDONLY); if (fd < 0 || fsync(fd)) die(p); close(fd); }

int main(int argc, char **argv) {
  if (argc < 7) { fprintf(stderr, "usage\n"); return 2; }
  root = argv[2]; sc = argv[3]; N = atoi(argv[4]); R = atoi(argv[5]); KMAX = atoi(argv[6]);
  same = !strcmp(sc, "samedir"); oracle = !strcmp(sc, "oracle"); isrmdir = !strcmp(sc, "rmdir");
  isrename = !strcmp(sc, "rename"); iscreate = !strcmp(sc, "create");
  char p[512];
  long recsz = ((slot(R, 0, 0) + 4095) / 4096) * 4096;
  if (!strcmp(argv[1], "setup")) {
    sprintf(p, "%s/b", root); mkdir(p, 0755);
    for (int i = 0; i < N; i++) { sprintf(p, "%s/a%d", root, i); mkdir(p, 0755); fsyncpath(p); }
    for (int r = 0; r < R && !iscreate; r++) {
      target(r, p);
      if (isrmdir) { if (mkdir(p, 0755)) die("mkdir d"); }
      else { int fd = open(p, O_CREAT | O_EXCL | O_WRONLY, 0644); if (fd < 0) die("create y"); fsync(fd); close(fd); }
    }
    sprintf(p, "%s/rec", root);
    int fd = open(p, O_CREAT | O_TRUNC | O_WRONLY, 0644); char *z = calloc(1, recsz);
    if (write(fd, z, recsz) != recsz || fsync(fd)) die("rec");
    close(fd);
    sprintf(p, "%s/b", root); fsyncpath(p); fsyncpath(root); sync();
    return 0;
  }
  CPUB = atoi(argv[7]); SYNCUS = atoi(argv[8]); GAPUS = atoi(argv[9]); dmname = argv[10];
  FILE *out = fopen(argv[11], "w"); if (!out) die("out");
  ctlfd = open("/dev/mapper/control", O_RDWR); if (ctlfd < 0) die("dm control");
  sprintf(p, "%s/rec", root); recfd = open(p, O_WRONLY); if (recfd < 0) die("rec open");
  alog = calloc((size_t)R * N * KMAX + 16, sizeof *alog); bb = calloc(R, sizeof(long)); be = calloc(R, sizeof(long));
  pthread_t tb, ts, ta[64];
  for (long i = 0; i < N; i++) pthread_create(&ta[i], 0, athr, (void *)i);
  pthread_create(&ts, 0, sthr, 0);
  pthread_create(&tb, 0, bthr, 0);
  pthread_join(tb, 0); pthread_join(ts, 0); for (int i = 0; i < N; i++) pthread_join(ta[i], 0);
  fprintf(out, "P %d %d\n", N, KMAX); fprintf(out, "T B %d\n", tids[64]); for (int i = 0; i < N; i++) fprintf(out, "T %d %d\n", i, tids[i]);
  for (int r = 0; r < R; r++) fprintf(out, "B %d %ld %ld\n", r, bb[r], be[r]);
  for (long j = 0; j < alen; j++) { arec *a = &alog[j]; fprintf(out, "A %d %d %d %ld %ld %ld %ld %d\n", a->r, a->i, a->k, a->cb, a->ce, a->sb, a->se, a->nd); }
  fclose(out);
  return 0;
}

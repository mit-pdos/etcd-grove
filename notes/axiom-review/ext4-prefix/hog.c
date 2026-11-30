// hog CPU BUSY_US SLEEP_US SECONDS: SCHED_FIFO prio 1 duty-cycle hog pinned to one CPU, hard cap 900 s.
#define _GNU_SOURCE
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>
static long now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1000000000L + t.tv_nsec; }
int main(int c, char **v) {
  int cpu = atoi(v[1]); long busy = atol(v[2]) * 1000, slp = atol(v[3]) * 1000, secs = atol(v[4]);
  if (secs > 900) secs = 900;
  cpu_set_t s; CPU_ZERO(&s); CPU_SET(cpu, &s); if (sched_setaffinity(0, sizeof s, &s)) { perror("aff"); return 1; }
  struct sched_param sp = {.sched_priority = 1}; if (sched_setscheduler(0, SCHED_FIFO, &sp)) { perror("fifo"); return 1; }
  long end = now() + secs * 1000000000L;
  struct timespec ts = {0, slp};
  while (now() < end) { long t = now() + busy; while (now() < t) ; nanosleep(&ts, 0); }
  return 0;
}

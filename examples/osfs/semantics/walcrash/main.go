//go:build linux && amd64

// Command walcrash measures, on the target stock-ext4 configuration (env_config.go), what etcd's first start
// does over the WAL states the B4 widening of the trust-boundary axiom bootstrap.wp_proof_dist admits
// (wal.bootResLeftD's three cases: walAreaFreshA, walAreaBlankA, walAreaUnnamedA), and over the two
// states it must keep excluding (WN-1: walNamed dropped; WT-1: the never-torn wand dropped). The
// scenarios, their outcomes and the Lean names are in ../doc.go ("etcd's first start over a crashed
// WAL"); run-on-stock-ext4.sh runs them on a filesystem of the stock-ext4 configuration and results.md records a run.
//
// The program is a set of steps, each one process (a crash or a restart is a new process):
//
//	walcrash newserver DATADIR      etcdserver.NewServer with a fixed one-member config (bootstrap's
//	                                code, the first start), its backend committed, then exit without
//	                                Close: prints the branch bootstrap took and the events it logged
//	walcrash serveput DATADIR KEY   NewServer, Start, Put KEY, Stop (a populated backend)
//	walcrash create WALDIR          wal.Create with etcd's metadata of that config, exit without Close
//	walcrash discard WALDIR         wal.Discard
//	walcrash tornsaves WALDIR       WT-1's writes: Save(Commit 1), Save(Commit 5) (neither syncs),
//	                                SaveSnapshot(Index 5, a ConfState); then the first state record's Type byte set
//	                                to 0 (the tear the model admits; see doc.go for why it is built,
//	                                not crashed into)
//	walcrash inspect DATADIR        the data directory's state: its tree (WAL segments by sha256) and
//	                                every bucket of member/snap/db (key count and sha256)
//	walcrash trace HOOK -- CMD...   runs CMD under ptrace and kills it (SIGKILL) at the entry of the
//	                                first fsync(2) after its first successful rename: wal.Create's
//	                                window between renaming dir.tmp to dir and fsyncing the parent, or
//	                                wal.Discard's between renaming dir to dir.tmp and syncDir. While
//	                                CMD is stopped there it runs HOOK (sh -c; "" for none): the power
//	                                loss variants copy the filesystem's image then.
package main

import (
	"context"
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"syscall"
	"time"

	bolt "go.etcd.io/bbolt"
	"go.uber.org/zap"
	"go.uber.org/zap/zapcore"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/config"
	"go.etcd.io/etcd/server/v3/etcdserver"
	"go.etcd.io/etcd/server/v3/features"
	"go.etcd.io/etcd/server/v3/storage/wal"
	"go.etcd.io/etcd/server/v3/storage/wal/walpb"
	"go.etcd.io/raft/v3/raftpb"
)

var events []string

// logger: Info and above recorded (bootstrap's branch messages), Warn and above on stderr.
func logger() *zap.Logger {
	enc := zapcore.NewJSONEncoder(zap.NewProductionEncoderConfig())
	rec := zapcore.RegisterHooks(zapcore.NewCore(enc, zapcore.AddSync(io.Discard), zap.InfoLevel),
		func(e zapcore.Entry) error { events = append(events, e.Message); return nil })
	return zap.New(zapcore.NewTee(rec, zapcore.NewCore(enc, zapcore.AddSync(os.Stderr), zap.WarnLevel)))
}

func cfg(dataDir string, lg *zap.Logger) config.ServerConfig {
	urls, _ := types.NewURLs([]string{"http://127.0.0.1:2380"})
	curls, _ := types.NewURLs([]string{"http://127.0.0.1:2379"})
	cluster, _ := types.NewURLsMap("node0=http://127.0.0.1:2380")
	return config.ServerConfig{
		Name: "node0", DataDir: dataDir, PeerURLs: urls, ClientURLs: curls,
		InitialPeerURLsMap: cluster, InitialClusterToken: "walcrash", NewCluster: true,
		SnapshotCount: 10000, SnapshotCatchUpEntries: 5000, TickMs: 10, ElectionTicks: 10,
		MaxTxnOps: 128, MaxRequestBytes: 1.5 * 1024 * 1024, Logger: lg,
		ServerFeatureGate: features.NewDefaultServerFeatureGate("walcrash", lg),
	}
}

var marks = []struct{ msg, tag string }{
	{"starting local member", "branch=fresh"},
	{"restarting local member", "branch=restart"},
	{"removed the backend of a WAL that holds no saved state", "event=removeBackendDurably"},
	{"discarded a WAL that holds no saved state", "event=Discard"},
	{"cannot tell whether the WAL holds saved state; keeping it", "event=Unsaved-error-WAL-kept"},
}

func report() {
	for _, e := range events {
		for _, m := range marks {
			if e == m.msg {
				fmt.Println(m.tag)
			}
		}
	}
}

func die(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, "walcrash:", err)
		os.Exit(1)
	}
}

func newServer(dataDir string) {
	fmt.Printf("exist(wal)=%v\n", wal.Exist(filepath.Join(dataDir, "member", "wal")))
	srv, err := etcdserver.NewServer(cfg(dataDir, logger()))
	report()
	die(err)
	srv.Backend().ForceCommit()
	fmt.Println("newserver: returned")
	os.Exit(0) // a kill: nothing closed; the page cache stays
}

func servePut(dataDir, key string) {
	srv, err := etcdserver.NewServer(cfg(dataDir, logger()))
	die(err)
	srv.Start()
	select {
	case <-srv.ReadyNotify():
	case <-time.After(20 * time.Second):
		die(fmt.Errorf("server not ready"))
	}
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	_, err = srv.Put(ctx, &pb.PutRequest{Key: []byte(key), Value: []byte("v")})
	cancel()
	die(err)
	srv.Backend().ForceCommit()
	srv.Stop()
	fmt.Println("serveput: put", key)
}

// etcd's WAL metadata for cfg's member and cluster, as NewServer's fresh branch writes it: read
// back from a scratch first start (marshalWALMetadata is unexported).
func metadata() []byte {
	d, err := os.MkdirTemp(os.Getenv("TMPDIR"), "walcrash-meta")
	die(err)
	defer os.RemoveAll(d)
	_, err = etcdserver.NewServer(cfg(d, zap.NewNop()))
	die(err)
	w, err := wal.OpenForRead(zap.NewNop(), filepath.Join(d, "member", "wal"), &walpb.Snapshot{Index: new(uint64(0)), Term: new(uint64(0))})
	die(err)
	md, _, _, err := w.ReadAll()
	die(err)
	return md
}

func tornSaves(walDir string) {
	lg := zap.NewNop()
	w, err := wal.Open(lg, walDir, &walpb.Snapshot{Index: new(uint64(0)), Term: new(uint64(0))})
	die(err)
	_, _, _, err = w.ReadAll()
	die(err)
	die(w.Save(&raftpb.HardState{Commit: new(uint64(1))}, nil)) // A: raft.MustSync false
	die(w.Save(&raftpb.HardState{Commit: new(uint64(5))}, nil)) // B: raft.MustSync false
	// S: the fork's SaveSnapshot refuses a non-initial snapshot without a ConfState (WT-1's text
	// omits it); any ConfState does, the restart never reaches it
	die(w.SaveSnapshot(&walpb.Snapshot{Index: new(uint64(5)), Term: new(uint64(0)), ConfState: &raftpb.ConfState{Voters: []uint64{1}}}))
	die(w.Close())
	seg := filepath.Join(walDir, "0000000000000000-0000000000000000.wal")
	f, err := os.OpenFile(seg, os.O_RDWR, 0)
	die(err)
	var off int64
	torn := false
	for !torn {
		var hdr [8]byte
		_, err = f.ReadAt(hdr[:], off)
		die(err)
		lenField := binary.LittleEndian.Uint64(hdr[:])
		if lenField == 0 {
			die(fmt.Errorf("no state record"))
		}
		recBytes := int64(lenField & ^(uint64(0xff) << 56))
		var pad int64
		if int64(lenField) < 0 {
			pad = int64((lenField >> 56) & 0x7)
		}
		rec := make([]byte, 2)
		_, err = f.ReadAt(rec, off+8)
		die(err)
		if rec[0] == 0x08 && rec[1] == byte(wal.StateType) { // field 1 (Type), varint StateType
			_, err = f.WriteAt([]byte{0}, off+9)
			die(err)
			die(f.Sync())
			fmt.Printf("tornsaves: Type byte of the first state record (frame at %d) set to 0\n", off)
			torn = true
		}
		off += 8 + recBytes + pad
	}
	die(f.Close())
	u, uerr := wal.Unsaved(lg, walDir)
	fmt.Printf("tornsaves: wal.Unsaved = %v, %v\n", u, uerr)
	snaps, verr := wal.ValidSnapshotEntries(lg, walDir)
	var ix []string
	for _, s := range snaps {
		ix = append(ix, fmt.Sprintf("(%d,%d)", s.GetIndex(), s.GetTerm()))
	}
	fmt.Printf("tornsaves: wal.ValidSnapshotEntries = [%s], %v\n", strings.Join(ix, " "), verr)
}

func sum(b []byte) string { h := sha256.Sum256(b); return fmt.Sprintf("%x", h[:6]) }

func inspect(dataDir string) {
	var lines []string
	filepath.WalkDir(dataDir, func(p string, d fs.DirEntry, err error) error {
		if err != nil || p == dataDir {
			return nil
		}
		rel, _ := filepath.Rel(dataDir, p)
		switch {
		case d.IsDir():
			lines = append(lines, "dir  "+rel)
		case strings.HasSuffix(p, ".wal"):
			b, _ := os.ReadFile(p)
			lines = append(lines, fmt.Sprintf("wal  %s %d sha=%s", rel, len(b), sum(b)))
		default:
			lines = append(lines, "file "+rel)
		}
		return nil
	})
	sort.Strings(lines)
	for _, l := range lines {
		fmt.Println(l)
	}
	db := filepath.Join(dataDir, "member", "snap", "db")
	if _, err := os.Stat(db); err != nil {
		fmt.Println("db: absent")
		return
	}
	b, err := bolt.Open(db, 0o600, &bolt.Options{ReadOnly: true, Timeout: 5 * time.Second})
	die(err)
	defer b.Close()
	die(b.View(func(tx *bolt.Tx) error {
		return tx.ForEach(func(name []byte, bk *bolt.Bucket) error {
			h := sha256.New()
			n := 0
			bk.ForEach(func(k, v []byte) error {
				n++
				h.Write(k)
				h.Write([]byte{0})
				h.Write(v)
				h.Write([]byte{0})
				return nil
			})
			fmt.Printf("bucket %-16s keys=%d sha=%x\n", name, n, h.Sum(nil)[:6])
			return nil
		})
	}))
}

const (
	sysFsync     = 74
	sysRename    = 82
	sysRenameat  = 264
	sysRenameat2 = 316
)

// trace runs args under ptrace (every thread) and kills it at the entry of the first fsync after its
// first successful rename, running hook first. It returns whether it killed.
func trace(hook string, args []string) bool {
	runtime.LockOSThread()
	cmd := exec.Command(args[0], args[1:]...)
	cmd.Stdout, cmd.Stderr = os.Stdout, os.Stderr
	cmd.SysProcAttr = &syscall.SysProcAttr{Ptrace: true}
	die(cmd.Start())
	pid := cmd.Process.Pid
	var ws syscall.WaitStatus
	_, err := syscall.Wait4(pid, &ws, syscall.WALL, nil)
	die(err)
	die(syscall.PtraceSetOptions(pid, syscall.PTRACE_O_TRACESYSGOOD|syscall.PTRACE_O_TRACECLONE|0x100000 /* EXITKILL */))
	die(syscall.PtraceSyscall(pid, 0))
	renamed := false
	for {
		tid, err := syscall.Wait4(-1, &ws, syscall.WALL, nil)
		if err != nil {
			return false
		}
		if !ws.Stopped() {
			continue
		}
		sig := 0
		switch s := ws.StopSignal(); {
		case s == syscall.SIGTRAP|0x80:
			var regs syscall.PtraceRegs
			if syscall.PtraceGetRegs(tid, &regs) == nil {
				entry := int64(regs.Rax) == -int64(syscall.ENOSYS)
				switch regs.Orig_rax {
				case sysRename, sysRenameat, sysRenameat2:
					if !entry && regs.Rax == 0 && !renamed {
						renamed = true
						fmt.Println("trace: the first rename returned")
					}
				case sysFsync:
					if entry && renamed {
						fdPath, _ := os.Readlink(fmt.Sprintf("/proc/%d/fd/%d", tid, regs.Rdi))
						fmt.Printf("trace: stopped at the entry of the fsync after the rename (fd %d: %s)\n", regs.Rdi, filepath.Base(fdPath))
						if hook != "" {
							c := exec.Command("sh", "-c", hook)
							c.Stdout, c.Stderr = os.Stdout, os.Stderr
							die(c.Run())
						}
						syscall.Kill(pid, syscall.SIGKILL)
						for {
							if _, err := syscall.Wait4(-1, &ws, syscall.WALL, nil); err != nil {
								break
							}
						}
						fmt.Println("trace: killed (SIGKILL) before that fsync ran")
						return true
					}
				}
			}
		case s == syscall.SIGTRAP || s == syscall.SIGSTOP:
			// a clone event, or a new thread's first stop
		default:
			sig = int(s)
		}
		syscall.PtraceSyscall(tid, sig)
	}
}

func main() {
	a := os.Args[1:]
	if len(a) < 2 {
		die(fmt.Errorf("usage: see the package comment"))
	}
	switch a[0] {
	case "newserver":
		newServer(a[1])
	case "serveput":
		servePut(a[1], a[2])
	case "create":
		w, err := wal.Create(zap.NewNop(), a[1], metadata())
		die(err)
		_ = w
		fmt.Println("create: returned")
		os.Exit(0)
	case "discard":
		die(wal.Discard(zap.NewNop(), a[1]))
		fmt.Println("discard: returned")
	case "tornsaves":
		tornSaves(a[1])
	case "inspect":
		inspect(a[1])
	case "trace":
		if len(a) < 4 || a[2] != "--" {
			die(fmt.Errorf("usage: walcrash trace HOOK -- CMD..."))
		}
		if !trace(a[1], a[3:]) {
			fmt.Println("trace: the command ended without reaching the point")
			os.Exit(3)
		}
	default:
		die(fmt.Errorf("unknown step %s", a[0]))
	}
}

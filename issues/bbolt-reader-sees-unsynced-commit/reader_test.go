package boltreader

// TestReaderSeesUnsyncedCommit: a read transaction returns a value that a power loss then erases.
//
// A child process (the "server", on the disk that loses power) opens a bbolt database with the
// default options (a sync at every commit), commits k = "0", then runs a writer that commits
// k = "1", "2", ... one Update after the other, each reported ("RET n") once Update returned,
// and a reader that runs View after View and reports each new value it reads ("SAW n"). The
// reports go over a pipe to this process (the "client", which never loses power), which keeps
// what it has read. At some point this process cuts the disk's power (dm-flakey drops every write),
// kills the child, unmounts and remounts the filesystem, reopens the database and reads k:
//
//   - k < the highest value a View returned to us before the cut: the read is lost (this bug);
//   - k < the highest value whose Update returned before the cut: an acknowledged commit lost
//     (not expected: bbolt syncs before Commit returns).
//
// When the cut comes (BOLTREADER_MODE):
//   - "react" (default): at the first SAW of a value above "0", at once;
//   - "random": at a random time 20-400 ms after the first commit, whatever was read.
//
// Widening the window (none by default):
//   - BOLTREADER_DELAY_MS=n: the disk's writes (and fdatasync's flushes) take n ms (dm-delay);
//   - built against a copy of bbolt with gofail's failpoints enabled (bbolt's own `make
//     gofail-enable`) and BOLTREADER_FAILPOINT=1: the child runs with
//     GOFAIL_FAILPOINTS=beforeSyncMetaPage=sleep(3000), bbolt's own failpoint between writeMeta's
//     metalock.Unlock and its fdatasync (tx.go), so the window lasts 3 s.
//
// BOLTREADER_TRIALS (default 20) trials, each on a fresh database file of the same disk. The test
// fails if any trial lost a read (or an acknowledged commit).

import (
	"bufio"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"

	bolt "go.etcd.io/bbolt"
)

func envInt(k string, def int) int {
	if v, err := strconv.Atoi(os.Getenv(k)); err == nil {
		return v
	}
	return def
}

// TestChild is the server process (run by TestReaderSeesUnsyncedCommit, never on its own).
func TestChild(t *testing.T) {
	path := os.Getenv("BOLTREADER_CHILD")
	if path == "" {
		t.Skip("child process only")
	}
	out := os.NewFile(3, "reports")
	var mu sync.Mutex
	emit := func(s string) {
		mu.Lock()
		out.Write([]byte(s + "\n"))
		mu.Unlock()
	}
	db, err := bolt.Open(path, 0o600, nil)
	if err != nil {
		emit("ERR " + err.Error())
		return
	}
	err = db.Update(func(tx *bolt.Tx) error {
		b, err := tx.CreateBucket([]byte("b"))
		if err != nil {
			return err
		}
		return b.Put([]byte("k"), []byte("0"))
	})
	if err != nil {
		emit("ERR " + err.Error())
		return
	}
	// the new file's name made durable (not what this test is about)
	if dir, err := os.Open(filepath.Dir(path)); err == nil {
		dir.Sync()
		dir.Close()
	}
	emit("READY")
	go func() {
		last := "0"
		for {
			var s string
			db.View(func(tx *bolt.Tx) error {
				s = string(tx.Bucket([]byte("b")).Get([]byte("k")))
				return nil
			})
			if s != last {
				emit("SAW " + s)
				last = s
			}
		}
	}()
	for i := 1; ; i++ {
		v := strconv.Itoa(i)
		if err := db.Update(func(tx *bolt.Tx) error { return tx.Bucket([]byte("b")).Put([]byte("k"), []byte(v)) }); err != nil {
			emit("ERR " + err.Error())
			select {}
		}
		emit("RET " + v)
	}
}

type reports struct {
	mu     sync.Mutex
	ready  chan struct{}
	firstS chan struct{}
	saw    int // the highest value a View returned
	ret    int // the highest value whose Update returned
	err    string
}

func (r *reports) read(f *os.File) {
	sc := bufio.NewScanner(f)
	readyDone, sawDone := false, false
	for sc.Scan() {
		parts := strings.SplitN(sc.Text(), " ", 2)
		r.mu.Lock()
		switch parts[0] {
		case "READY":
			if !readyDone {
				readyDone = true
				close(r.ready)
			}
		case "SAW":
			n, _ := strconv.Atoi(parts[1])
			if n > r.saw {
				r.saw = n
			}
			if n > 0 && !sawDone {
				sawDone = true
				close(r.firstS)
			}
		case "RET":
			n, _ := strconv.Atoi(parts[1])
			if n > r.ret {
				r.ret = n
			}
		case "ERR":
			r.err = parts[1]
		}
		r.mu.Unlock()
	}
}

func TestReaderSeesUnsyncedCommit(t *testing.T) {
	trials := envInt("BOLTREADER_TRIALS", 20)
	mode := os.Getenv("BOLTREADER_MODE")
	if mode == "" {
		mode = "react"
	}
	delayMs := envInt("BOLTREADER_DELAY_MS", 0)
	failpoint := os.Getenv("BOLTREADER_FAILPOINT") == "1"
	d := newDisk(t, delayMs)
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	lostReads, lostAcks, valid := 0, 0, 0
	for trial := 0; trial < trials; trial++ {
		path := filepath.Join(d.mnt, fmt.Sprintf("db%d", trial))
		pr, pw, err := os.Pipe()
		if err != nil {
			t.Fatal(err)
		}
		cmd := exec.Command(exe, "-test.run=^TestChild$")
		cmd.Env = append(os.Environ(), "BOLTREADER_CHILD="+path)
		if failpoint {
			cmd.Env = append(cmd.Env, "GOFAIL_FAILPOINTS=beforeSyncMetaPage=sleep(3000)")
		}
		cmd.ExtraFiles = []*os.File{pw}
		cmd.Stdout, cmd.Stderr = os.Stderr, os.Stderr
		if err := cmd.Start(); err != nil {
			t.Fatal(err)
		}
		pw.Close()
		r := &reports{ready: make(chan struct{}), firstS: make(chan struct{})}
		done := make(chan struct{})
		go func() { r.read(pr); close(done) }()
		select {
		case <-r.ready:
		case <-time.After(30 * time.Second):
			cmd.Process.Kill()
			t.Fatalf("trial %d: the child never got ready (%s)", trial, r.err)
		}
		switch mode {
		case "react":
			select {
			case <-r.firstS:
			case <-time.After(30 * time.Second):
				t.Fatalf("trial %d: no View saw a new value", trial)
			}
		default:
			time.Sleep(time.Duration(20+rand.Intn(380)) * time.Millisecond)
		}
		// what the client holds before the power is cut
		r.mu.Lock()
		saw, ret := r.saw, r.ret
		r.mu.Unlock()
		t0 := time.Now()
		if err := d.cut(); err != nil {
			t.Fatal(err)
		}
		cut := time.Since(t0)
		cmd.Process.Signal(syscall.SIGKILL)
		cmd.Wait()
		<-done
		pr.Close()
		if err := d.restore(); err != nil {
			t.Fatal(err)
		}
		db, err := bolt.Open(path, 0o600, nil)
		if err != nil {
			t.Fatalf("trial %d: reopen: %v", trial, err)
		}
		var got string
		var checkErrs []string
		db.View(func(tx *bolt.Tx) error {
			if b := tx.Bucket([]byte("b")); b != nil {
				got = string(b.Get([]byte("k")))
			}
			for e := range tx.Check() {
				checkErrs = append(checkErrs, e.Error())
			}
			return nil
		})
		db.Close()
		k, convErr := strconv.Atoi(got)
		verdict := "ok"
		switch {
		case convErr != nil || len(checkErrs) > 0:
			verdict = fmt.Sprintf("BROKEN (k=%q, check: %v)", got, checkErrs)
		case k < ret:
			verdict = "LOST ACKNOWLEDGED COMMIT"
			lostAcks++
		case k < saw:
			verdict = "LOST READ: a View returned a value the database no longer holds"
			lostReads++
		}
		if saw > ret {
			valid++ // the cut came while a value was visible to readers before its Update returned
		}
		t.Logf("trial %d: client held: View returned up to %d, Update returned up to %d; power cut (%v to switch); after reboot k = %d: %s",
			trial, saw, ret, cut.Round(time.Millisecond), k, verdict)
	}
	t.Logf("%d trials (mode %s, delay %d ms, failpoint %v): %d with a read ahead of the last returned Update at the cut, %d lost reads, %d lost acknowledged commits",
		trials, mode, delayMs, failpoint, valid, lostReads, lostAcks)
	if lostReads > 0 || lostAcks > 0 {
		t.Fail()
	}
}

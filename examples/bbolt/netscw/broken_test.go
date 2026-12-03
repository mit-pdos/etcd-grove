package netscw

import (
	"bytes"
	"errors"
	"fmt"
	"math/rand"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/lib/robust"
	bolt "go.etcd.io/bbolt"
)

// errLose makes bbolt roll back a one-shot Update (its function's error).
var errLose = errors.New("netscw test: lose the update")

// brokenServer is Server with a fault of kind mode, for TestBrokenServer:
//   - "lose": a writable transaction is rolled back but answered as committed (an acknowledged
//     commit lost);
//   - "split": a one-shot Update runs each operation in a transaction of its own (not atomic), and a
//     session's operations each in one too (so its reads are not of one moment);
//   - "nosync": the real server over a database opened with NoSync (a commit is acknowledged before
//     it is durable: a power loss loses it).
func brokenServer(d Deployment, mode string) {
	var opts *bolt.Options
	if mode == "nosync" {
		opts = &bolt.Options{NoSync: true}
	}
	db, err := bolt.Open(filepath.Join(d.Dir, "db"), 0o600, opts)
	if err != nil {
		return
	}
	l, err := net.Listen("tcp", d.Server)
	if err != nil {
		return
	}
	for {
		c, err := l.Accept()
		if err != nil {
			continue
		}
		if mode == "nosync" {
			go serve(db, c)
		} else {
			go serveBroken(db, c, mode)
		}
	}
}

func serveBroken(db *bolt.DB, c net.Conn, mode string) {
	defer c.Close()
	d, ok := recv(c)
	if !ok {
		return
	}
	switch kind := d.byte1(); kind {
	case reqUpdate, reqView:
		if kind == reqView {
			var rs []Result
			err := db.View(func(tx *bolt.Tx) error { rs = runOps(tx, &d); return nil })
			answer(c, err, rs)
			return
		}
		if mode == "lose" {
			var rs []Result
			err := db.Update(func(tx *bolt.Tx) error { rs = runOps(tx, &d); return errLose })
			if err == errLose {
				err = nil
			}
			answer(c, err, rs)
			return
		}
		var rs []Result
		var err error
		n := d.u64()
		for i := uint64(0); i < n && d.ok && err == nil; i++ {
			op := d.op()
			err = db.Update(func(tx *bolt.Tx) error { rs = append(rs, runOp(tx, op)); return nil })
		}
		answer(c, err, rs)
	case reqBegin:
		writable := d.bool1()
		if mode == "lose" {
			tx, err := db.Begin(writable)
			if err != nil {
				return
			}
			defer tx.Rollback()
			var e enc
			e.byte1(codeOK)
			if !send(c, e.b) {
				return
			}
			for {
				d, ok := recv(c)
				if !ok {
					return
				}
				if d.byte1() == reqOp {
					var e enc
					e.result(runOp(tx, d.op()))
					send(c, e.b)
					continue
				}
				// the end: rolled back (by the deferred Rollback), answered as the real one's
				var e enc
				if d.bool1() && !writable {
					e.byte1(codeTxNotWritable)
				} else {
					e.byte1(codeOK)
				}
				send(c, e.b)
				return
			}
		}
		var e enc
		e.byte1(codeOK)
		if !send(c, e.b) {
			return
		}
		for {
			d, ok := recv(c)
			if !ok {
				return
			}
			if d.byte1() == reqOp {
				op := d.op()
				var r Result
				if writable {
					db.Update(func(tx *bolt.Tx) error { r = runOp(tx, op); return nil })
				} else {
					db.View(func(tx *bolt.Tx) error { r = runOp(tx, op); return nil })
				}
				var e enc
				e.result(r)
				send(c, e.b)
				continue
			}
			// the end: each operation already committed on its own
			var e enc
			if d.bool1() && !writable {
				e.byte1(codeTxNotWritable)
			} else {
				e.byte1(codeOK)
			}
			send(c, e.b)
			return
		}
	}
}

// runChecker runs the checker's process against the server at addr for at most window, and
// returns its error and output: nil if it was still running then (and was killed).
func runChecker(t *testing.T, addr string, window time.Duration) (error, string) {
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command(exe, "check", addr, "")
	cmd.Env = append(os.Environ(), "NETSCW_PROC=1")
	cmd.SysProcAttr = &syscall.SysProcAttr{Pdeathsig: syscall.SIGKILL}
	var out bytes.Buffer
	cmd.Stdout, cmd.Stderr = &out, &out
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	done := make(chan error, 1)
	go func() { done <- cmd.Wait() }()
	select {
	case err := <-done:
		if err == nil {
			err = fmt.Errorf("the checker returned")
		}
		return err, out.String()
	case <-time.After(window):
		cmd.Process.Kill()
		<-done
		return nil, out.String()
	}
}

// startServer starts a server process of role on a fresh loopback address and directory, and
// returns its address and a function that kills it.
func startServer(t *testing.T, role string) (string, func()) {
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	addr := fmt.Sprintf("127.0.%d.%d:%d", 1+rand.Intn(250), 1+rand.Intn(250), 2000+rand.Intn(30000))
	cmd := exec.Command(exe, role, addr, t.TempDir())
	cmd.Env = append(os.Environ(), "NETSCW_PROC=1")
	cmd.SysProcAttr = &syscall.SysProcAttr{Pdeathsig: syscall.SIGKILL}
	var out bytes.Buffer
	cmd.Stdout, cmd.Stderr = &out, &out
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	for start := time.Now(); ; time.Sleep(20 * time.Millisecond) {
		if c, err := net.Dial("tcp", addr); err == nil {
			c.Close()
			break
		}
		if time.Since(start) > 30*time.Second {
			cmd.Process.Kill()
			t.Fatalf("%s at %s did not listen: %s", role, addr, out.String())
		}
	}
	return addr, func() {
		cmd.Process.Kill()
		cmd.Wait()
	}
}

const panicMsg = "panic: netscw: bbolt's transactions are not strictly serializable, or lost an acknowledged commit"

// TestBrokenServer shows that the check has teeth: against a server that loses acknowledged
// commits, or one whose transactions are not atomic, the checker panics with its message within
// the window; against the real server (no crash: TestDeployment has them) it runs the whole window
// without a panic.
func TestBrokenServer(t *testing.T) {
	w := window()
	for _, mode := range []string{"lose", "split"} {
		t.Run(mode, func(t *testing.T) {
			addr, kill := startServer(t, "broken-"+mode)
			defer kill()
			err, out := runChecker(t, addr, w)
			if err == nil || !strings.Contains(out, panicMsg) {
				t.Fatalf("the checker did not panic against a %s server (%v):\n%s", mode, err, tail(out))
			}
			t.Logf("the checker panicked, as it should, after %d rounds", strings.Count(out, "round "))
		})
	}
	t.Run("real", func(t *testing.T) {
		addr, kill := startServer(t, "server")
		defer kill()
		if err, out := runChecker(t, addr, w/2); err != nil {
			t.Fatalf("the checker failed against the real server (%v):\n%s", err, tail(out))
		} else {
			t.Logf("%d rounds, no panic", strings.Count(out, "round "))
		}
	})
}

func tail(s string) string {
	lines := strings.Split(s, "\n")
	if len(lines) > 30 {
		lines = lines[len(lines)-30:]
	}
	return strings.Join(lines, "\n")
}

// TestDeploymentNoSync shows that the durability check has teeth: the deployment (deploy) with a
// server whose database skips fsync (NoSync), under power losses of its disk, makes the checker
// panic within the window (a round's acknowledged commit lost by a power loss, then not read back).
// It needs dm-flakey disks (root): it is skipped without them.
func TestDeploymentNoSync(t *testing.T) {
	if robust.RerunTest(t, "TestDeploymentNoSync", "10m", testing.Short(), keepLogEnv()) {
		return
	}
	if robust.NetnsAvailable() != nil || robust.PowerAvailable() != nil {
		t.Skip("no namespaces or no dm-flakey disks: no power loss")
	}
	failure, total, rounds, r, mode := deploy(t, "broken-nosync")
	t.Logf("%s: %s; %d rounds checked: %s", mode, r.Stats.String(), rounds, total)
	if failure == nil || !strings.Contains(failure.Error(), panicMsg) {
		t.Fatalf("the checker did not panic against a NoSync server under power losses (%v)", failure)
	}
	t.Logf("the checker panicked, as it should, after %d power losses", r.Stats.PowerLosses.Load())
}

package etcdapi

import (
	"bytes"
	"fmt"
	"math/rand"
	"net"
	"os"
	"os/exec"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/lib/robust"
	bolt "go.etcd.io/bbolt"
)

// brokenServer is Server with a fault of kind mode, for TestBrokenServer and TestDeploymentNoSync:
//   - "lose": a writable transaction of one round trip is rolled back but answered as committed (an
//     acknowledged commit lost);
//   - "split": a transaction of one round trip runs each operation in a transaction of its own (not
//     atomic);
//   - "defrag": a defragmentation drops the last entry of each bucket it copies;
//   - "nosync": the real server over a database opened with NoSync (a commit is acknowledged before
//     it is durable: a power loss loses it).
func brokenServer(d Deployment, mode string) {
	opts := etcdOptions()
	if mode == "nosync" {
		opts.NoSync = true
	}
	db, err := bolt.Open(d.Dir+"/db", 0o600, opts)
	if err != nil {
		return
	}
	s := &server{dir: d.Dir, db: db}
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
			go s.serve(c)
		} else {
			go serveBroken(s, c, mode)
		}
	}
}

// serveBroken is serve with the fault of kind mode.
func serveBroken(s *server, c net.Conn, mode string) {
	defer c.Close()
	d, ok := recv(c)
	if !ok {
		return
	}
	kind := d.byte1()
	if kind == reqDefrag {
		limit := d.u64()
		if !d.ok {
			return
		}
		code := codeOK
		if mode == "defrag" {
			code = brokenDefrag(s, limit)
		} else {
			code = s.defrag(limit)
		}
		var e enc
		e.byte1(code)
		send(c, e.b)
		return
	}
	s.mu.RLock()
	defer s.mu.RUnlock()
	switch kind {
	case reqTxn:
		writable := d.bool1()
		commit := d.bool1()
		ops := d.ops()
		if !d.ok {
			return
		}
		switch {
		case mode == "lose" && writable && commit:
			_, rs := s.oneShot(writable, false, ops)
			answer(c, codeOK, rs)
		case mode == "split":
			var rs []Result
			for _, op := range ops {
				_, r := s.oneShot(writable, commit, []Op{op})
				rs = append(rs, r...)
			}
			answer(c, codeOK, rs)
		default:
			code, rs := s.oneShot(writable, commit, ops)
			answer(c, code, rs)
		}
	case reqView:
		ops := d.ops()
		if d.ok {
			code, rs := s.view(ops)
			answer(c, code, rs)
		}
	case reqShared:
		ops := d.ops()
		if d.ok {
			code, rs := s.shared(ops)
			answer(c, code, rs)
		}
	case reqBegin:
		writable := d.bool1()
		if !d.ok {
			return
		}
		tx, err := s.db.Begin(writable)
		var e enc
		if err != nil {
			e.byte1(codeErr)
			send(c, e.b)
			return
		}
		e.byte1(codeOK)
		if send(c, e.b) {
			s.serveSession(tx, writable, c)
		} else {
			rollback(tx)
		}
	}
}

// brokenDefrag is defrag whose copy drops the last entry of each bucket.
func brokenDefrag(s *server, limit uint64) byte {
	s.mu.Lock()
	defer s.mu.Unlock()
	tmpPath, dbPath := s.dir+"/db.tmp", s.dir+"/db"
	os.Remove(tmpPath)
	opts := etcdOptions()
	opts.NoSync = true
	tmpdb, err := bolt.Open(tmpPath, 0o600, opts)
	if err != nil {
		return codeErr
	}
	err = tmpdb.Update(func(tmptx *bolt.Tx) error {
		return s.db.View(func(tx *bolt.Tx) error {
			return tx.ForEach(func(name []byte, b *bolt.Bucket) error {
				tmpb, err := tmptx.CreateBucketIfNotExists(name)
				if err != nil {
					return err
				}
				ps := forEach(b)
				for i := 0; i+1 < len(ps); i++ {
					if err := tmpb.Put([]byte(ps[i].Key), []byte(ps[i].Val)); err != nil {
						return err
					}
				}
				return nil
			})
		})
	})
	if err != nil {
		tmpdb.Close()
		return codeErr
	}
	if s.db.Close() != nil || tmpdb.Sync() != nil || tmpdb.Close() != nil || os.Rename(tmpPath, dbPath) != nil ||
		syncDir(s.dir) != nil {
		panic("brokenDefrag")
	}
	db, err := bolt.Open(dbPath, 0o600, etcdOptions())
	if err != nil {
		panic("brokenDefrag")
	}
	s.db = db
	return codeOK
}

// runChecker runs the checker (role "check") against the server at addr for window, and returns its
// error and output: nil if it was still running then (and was killed).
func runChecker(t *testing.T, addr string, window time.Duration) (error, string) {
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command(exe, "check", addr, "")
	cmd.Env = append(os.Environ(), "ETCDAPI_PROC=1")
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
	cmd.Env = append(os.Environ(), "ETCDAPI_PROC=1")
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

const panicMsg = "panic: etcdapi: bbolt's transactions are not strictly serializable, or lost an acknowledged commit"

// TestBrokenServer shows that the check has teeth: against a server that loses acknowledged
// commits, one whose transactions are not atomic, or one whose defragmentation loses data, the
// checker panics with its message within the window; against the real server (no crash:
// TestDeployment has them) it runs the whole window without a panic.
func TestBrokenServer(t *testing.T) {
	w := window()
	for _, mode := range []string{"lose", "split", "defrag"} {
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

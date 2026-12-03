package kvsimple

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"math/rand"
	"net"
	"os"
	"os/exec"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/raft/kvraft"
)

// The test runs every machine's program as a process of the test binary itself (KVSIMPLE_ROLE
// set: "replica" or "check"), on the loopback interface. The deployment reaches the processes in
// the environment.
func TestMain(m *testing.M) {
	switch os.Getenv("KVSIMPLE_ROLE") {
	case "":
		os.Exit(m.Run())
	case "replica":
		i, _ := strconv.ParseUint(os.Getenv("KVSIMPLE_INDEX"), 10, 64)
		Replica(envDeployment(), i)
		// a replica that returns: its deployment was not well formed
		os.Exit(3)
	case "check":
		Check(envDeployment())
		os.Exit(0)
	}
}

func envDeployment() Deployment {
	v, _ := strconv.ParseUint(os.Getenv("KVSIMPLE_VOTERS"), 10, 64)
	return Deployment{Replicas: strings.Split(os.Getenv("KVSIMPLE_ADDRS"), ","), Voters: v,
		Dir: os.Getenv("KVSIMPLE_DIR")}
}

// addrs is n loopback addresses at a random port (below Linux's ephemeral range, which AddrOk
// excludes), on a random /24 of 127/8 so that two tests do not collide.
func addrs(n int) []string {
	port := 2000 + rand.Intn(30000)
	net3 := 1 + rand.Intn(250)
	var as []string
	for i := 0; i < n; i++ {
		as = append(as, fmt.Sprintf("127.0.%d.%d:%d", net3, i+1, port))
	}
	return as
}

// proc is one process of the test binary in a role, restartable.
type proc struct {
	t      *testing.T
	env    []string
	mu     sync.Mutex
	cmd    *exec.Cmd
	exited chan struct{} // closed once cmd has exited and been waited for
	stderr *bytes.Buffer
	failed atomic.Bool // the process exited by itself (a panic, or a refused deployment)
}

func (p *proc) start() {
	exe, err := os.Executable()
	if err != nil {
		p.t.Fatal(err)
	}
	cmd := exec.Command(exe)
	cmd.Env = append(os.Environ(), p.env...)
	dieWithParent(cmd)
	buf := &bytes.Buffer{}
	cmd.Stderr = buf
	if err := cmd.Start(); err != nil {
		p.t.Fatal(err)
	}
	exited := make(chan struct{})
	p.mu.Lock()
	p.cmd, p.exited, p.stderr = cmd, exited, buf
	p.mu.Unlock()
	go func() {
		err := cmd.Wait()
		close(exited)
		p.mu.Lock()
		killed := p.cmd != cmd
		p.mu.Unlock()
		if !killed {
			p.failed.Store(true)
			p.t.Errorf("process %v exited by itself (%v):\n%s", p.env, err, buf.String())
		}
	}()
}

// kill kills the process (SIGKILL: a crash; the file system is not touched, as after a
// crash whose file system is synced before the restart) and returns once it has exited.
func (p *proc) kill() {
	p.mu.Lock()
	cmd, exited := p.cmd, p.exited
	p.cmd = nil
	p.mu.Unlock()
	if cmd != nil {
		cmd.Process.Kill()
		<-exited
	}
}

func env(d Deployment, dir string) []string {
	return []string{"KVSIMPLE_ADDRS=" + strings.Join(d.Replicas, ","),
		"KVSIMPLE_VOTERS=" + strconv.FormatUint(d.Voters, 10), "KVSIMPLE_DIR=" + dir}
}

// window is how long a deployment runs: the checker's reconfiguration goroutine forks a thread per
// change, without end, and that flood may keep its Put or Get from ever being answered (which the
// theorem allows: it says no machine panics, not that the checker finishes), so the tests run each
// deployment for this long and then stop it.
const window = 10 * time.Second

// checkResult is how the checker's process ended.
type checkResult struct {
	returned bool   // Check returned (its Get was compared with its Put, equal)
	err      error  // the process exited by itself with an error (a panic): the test fails
	out      string // what it wrote, if err
}

// check runs Check(d) as a process of its own, as the checker's machine, until it exits or the
// window ends (then it is killed: a run still going is no failure). started is closed once it runs.
func check(t *testing.T, d Deployment, started chan<- struct{}) checkResult {
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command(exe)
	cmd.Env = append(append(os.Environ(), env(d, "")...), "KVSIMPLE_ROLE=check")
	dieWithParent(cmd)
	buf := &bytes.Buffer{}
	cmd.Stderr = buf
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	if started != nil {
		close(started)
	}
	done := make(chan error, 1)
	go func() { done <- cmd.Wait() }()
	select {
	case err := <-done:
		if err != nil {
			return checkResult{err: err, out: buf.String()}
		}
		return checkResult{returned: true}
	case <-time.After(window):
		cmd.Process.Kill()
		<-done
		return checkResult{}
	}
}

// anyReplica is a random replica's address.
func anyReplica(d Deployment) string {
	return d.Replicas[rand.Intn(len(d.Replicas))]
}

// status is replica addr's status, if it answers.
func status(addr string) (kvraft.Status, bool) {
	b, ok := kvraft.Request(addr, kvraft.ReqStatus, opTimeout, nil)
	if !ok {
		return kvraft.Status{}, false
	}
	return kvraft.GetStatus(b)
}

// confKey is a configuration, as a string.
func confKey(s kvraft.Status) string {
	return fmt.Sprint(s.Conf.GetVoters(), s.Conf.GetLearners(), s.Conf.GetVotersOutgoing(), s.Conf.GetLearnersNext())
}

// run runs deployment d for real, for at most the window: its replicas, crashed (killed) and
// restarted at random, and the checker. It fails the test if a machine's program exits by itself
// (a panic, or a refused deployment), which the theorem excludes. It reports whether, while the
// checker ran, the configuration changed (committed: only the checker's own reconfiguration
// threads change it; with one replica no change may apply) and a replica crashed and restarted
// (with more than one replica). Whether the checker's Put and Get completed is logged only.
func run(t *testing.T, d Deployment) (exercised bool) {
	if !WellFormed(d) {
		t.Fatalf("%+v not well formed", d)
	}
	var replicas []*proc
	for i := range d.Replicas {
		p := &proc{t: t, env: append(env(d, t.TempDir()), "KVSIMPLE_ROLE=replica", "KVSIMPLE_INDEX="+strconv.Itoa(i))}
		p.start()
		replicas = append(replicas, p)
	}
	defer func() {
		for _, p := range replicas {
			p.kill()
		}
	}()
	// wait for a leader, so that the bootstrap configuration is the one seen first
	var boot string
	for start := time.Now(); ; {
		if s, ok := status(anyReplica(d)); ok && s.Lead != 0 {
			boot = confKey(s)
			break
		}
		if time.Since(start) > time.Minute {
			t.Fatal("no leader in a minute")
		}
		time.Sleep(10 * time.Millisecond)
	}

	var checking atomic.Bool // the checker is running
	var changed, crashed atomic.Bool
	stop := make(chan struct{})
	var wg sync.WaitGroup
	wg.Add(2)
	// the configurations the replicas report, polled
	go func() {
		defer wg.Done()
		for {
			select {
			case <-stop:
				return
			case <-time.After(5 * time.Millisecond):
			}
			if s, ok := status(anyReplica(d)); ok && confKey(s) != boot && checking.Load() {
				changed.Store(true)
			}
		}
	}()
	// crashes: the leader killed as soon as the checker starts (so that its operations wait for
	// a new one), then random replicas, each restarted 50ms later
	started := make(chan struct{})
	go func() {
		defer wg.Done()
		<-started
		first := true
		for {
			p := replicas[rand.Intn(len(replicas))]
			if first {
				if s, ok := status(d.Replicas[0]); ok && s.Lead >= 1 && s.Lead <= uint64(len(replicas)) {
					p = replicas[s.Lead-1]
				}
				first = false
			}
			if len(replicas) > 1 || rand.Intn(2) == 0 {
				during := checking.Load()
				p.kill()
				time.Sleep(50 * time.Millisecond)
				p.start()
				if during {
					crashed.Store(true)
				}
			}
			select {
			case <-stop:
				return
			case <-time.After(time.Duration(100+rand.Intn(200)) * time.Millisecond):
			}
		}
	}()

	checking.Store(true)
	r := check(t, d, started)
	checking.Store(false)
	close(stop)
	wg.Wait()
	if r.err != nil {
		t.Fatalf("Check failed (%v):\n%s", r.err, r.out)
	}
	written := false
	if r.returned {
		// the checker's write reached the replicas
		for start := time.Now(); ; {
			s, ok := status(anyReplica(d))
			if ok && s.Contents["x"] == "1" {
				written = true
				break
			}
			if time.Since(start) > 10*time.Second {
				t.Fatal("Check returned, but no replica holds its write")
			}
			time.Sleep(10 * time.Millisecond)
		}
	}
	t.Logf("%d replicas, %d voters: configuration changed while checking %v, crash while checking %v; "+
		"Put and Get completed within %v: %v (information only)",
		len(d.Replicas), d.Voters, changed.Load(), crashed.Load(), window, r.returned && written)
	return changed.Load() && (len(d.Replicas) == 1 || crashed.Load())
}

// TestDeployment runs real deployments (non-vacuity of the top-level theorem): kvraft's
// replicas crashing and restarting, and the checker, while its goroutine's threads change the
// configuration and replicas crash, each run for at most the window. A run passes if no machine's
// program exits by itself; the test needs a run that also saw a committed configuration change and
// (with more than one replica) a crash and restart while the checker ran. Whether the checker's
// Put and Get completed is logged, not required (the theorem is safety only).
func TestDeployment(t *testing.T) {
	for _, c := range []struct{ n, voters int }{
		{1, 1}, {3, 3}, {3, 1}, {5, 3},
	} {
		t.Run(fmt.Sprintf("%d-%d", c.n, c.voters), func(t *testing.T) {
			// a checker that is done before a change or a crash proves nothing about them:
			// run fresh deployments until one has both while the checker runs
			for try := 0; ; try++ {
				if try == 5 {
					t.Fatal("no run had a configuration change and a crash while the checker ran")
				}
				if run(t, Deployment{Replicas: addrs(c.n), Voters: uint64(c.voters), Dir: "/unused"}) || t.Failed() {
					break
				}
			}
		})
	}
}

// TestWellFormed checks which deployments WellFormed accepts, each clause shown to reject.
func TestWellFormed(t *testing.T) {
	as := []string{"10.0.0.1:7001", "10.0.0.2:7001", "10.0.0.3:7001"}
	for _, d := range []Deployment{
		{Replicas: as, Voters: 3, Dir: "/var/lib/kvsimple"},
		{Replicas: as, Voters: 1, Dir: ""},
		{Replicas: as[:1], Voters: 1, Dir: "d"},
	} {
		if !WellFormed(d) {
			t.Errorf("%+v rejected", d)
		}
	}
	for name, d := range map[string]Deployment{
		"no replica":        {Replicas: nil, Voters: 1},
		"no voter":          {Replicas: as, Voters: 0},
		"too many voters":   {Replicas: as, Voters: 4},
		"duplicate address": {Replicas: []string{as[0], as[0]}, Voters: 1},
		"malformed address": {Replicas: []string{"localhost:7001"}, Voters: 1},
		"ephemeral port":    {Replicas: []string{"10.0.0.1:40000"}, Voters: 1},
	} {
		if WellFormed(d) {
			t.Errorf("%s: %+v accepted", name, d)
		}
	}
}

// fakeStore serves kvraft's client requests at addr from one map shared by every fake replica
// (a correct, unreplicated store; a configuration change is answered and ignored), except that,
// if broken, it loses every Put (it answers it but keeps the old value).
type fakeStore struct {
	broken bool
	mu     sync.Mutex
	kv     map[string]string
	seen   map[string]string // answered operations, by encoding (kvraft's applied)
}

func (f *fakeStore) serve(t *testing.T, addr string) net.Listener {
	l, err := net.Listen("tcp", addr)
	if err != nil {
		t.Fatal(err)
	}
	go func() {
		for {
			c, err := l.Accept()
			if err != nil {
				return
			}
			go f.serveConn(c)
		}
	}()
	return l
}

func (f *fakeStore) serveConn(c net.Conn) {
	defer c.Close()
	var hello [1]byte
	var n [8]byte
	if _, err := c.Read(hello[:]); err != nil || hello[0] != 'C' {
		return
	}
	if _, err := readFull(c, n[:]); err != nil {
		return
	}
	body := make([]byte, binary.LittleEndian.Uint64(n[:]))
	if _, err := readFull(c, body); err != nil || len(body) < 9 {
		return
	}
	kind, p := body[0], body[9:]
	ans := ""
	f.mu.Lock()
	switch kind {
	case kvraft.ReqPropose: // id (8), kind (1), key length (8), key, value
		klen := binary.LittleEndian.Uint64(p[9:])
		key, val := string(p[17:17+klen]), string(p[17+klen:])
		if v, done := f.seen[string(p)]; done {
			ans = v
		} else {
			if p[8] == kvraft.OpPut && !f.broken {
				f.kv[key] = val
			}
			ans = f.kv[key]
			f.seen[string(p)] = ans
		}
	case kvraft.ReqRead: // sequence number (8), key length (8), key
		ans = f.kv[string(p[16:])]
	}
	f.mu.Unlock()
	resp := append([]byte{1}, ans...)
	binary.LittleEndian.PutUint64(n[:], uint64(len(resp)))
	c.Write(append(n[:], resp...))
}

func readFull(c net.Conn, b []byte) (int, error) {
	got := 0
	for got < len(b) {
		k, err := c.Read(b[got:])
		got += k
		if err != nil {
			return got, err
		}
	}
	return got, nil
}

// checkFake runs the checker's process against fake replicas serving one fakeStore, for at most
// the window.
func checkFake(t *testing.T, broken bool) checkResult {
	f := &fakeStore{broken: broken, kv: map[string]string{}, seen: map[string]string{}}
	d := Deployment{Replicas: addrs(3), Voters: 3, Dir: "/unused"}
	for _, a := range d.Replicas {
		defer f.serve(t, a).Close()
	}
	return check(t, d, nil)
}

// TestBrokenStore shows that the checker's assertion bites: against a store that loses writes,
// Check panics; against the same fake store unbroken, it returns (so the panic is the store's
// fault, not the fake's). The fake answers at once, so the Put and Get get through the flood of
// reconfiguration requests within the window.
func TestBrokenStore(t *testing.T) {
	if r := checkFake(t, false); !r.returned {
		t.Fatalf("Check did not return against a correct store (%v):\n%s", r.err, r.out)
	}
	r := checkFake(t, true)
	if r.err == nil || !strings.Contains(r.out, "panic: kvsimple: a Get did not return the value of the Put before it") {
		t.Fatalf("Check did not panic against a store that loses writes (%+v)", r)
	}
	t.Logf("Check panicked, as it should: %s", strings.SplitN(r.out, "\n", 2)[0])
}

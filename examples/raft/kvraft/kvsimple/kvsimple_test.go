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

// The test runs every replica and every reconfiguration client as a process of the test binary
// itself (KVSIMPLE_ROLE set), on the loopback interface, and the checker in the test's own
// process. The deployment reaches the processes in the environment.
func TestMain(m *testing.M) {
	switch os.Getenv("KVSIMPLE_ROLE") {
	case "":
		os.Exit(m.Run())
	case "replica":
		i, _ := strconv.ParseUint(os.Getenv("KVSIMPLE_INDEX"), 10, 64)
		Replica(envDeployment(), i)
	case "reconfigure":
		Reconfigure(envDeployment())
	}
	// a program that returns: its deployment was not well formed
	os.Exit(3)
}

func envDeployment() Deployment {
	v, _ := strconv.ParseUint(os.Getenv("KVSIMPLE_VOTERS"), 10, 64)
	r, _ := strconv.ParseUint(os.Getenv("KVSIMPLE_RECONFIGURERS"), 10, 64)
	return Deployment{Replicas: strings.Split(os.Getenv("KVSIMPLE_ADDRS"), ","), Voters: v,
		Dir: os.Getenv("KVSIMPLE_DIR"), Reconfigurers: r}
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
	buf := &bytes.Buffer{}
	cmd.Stderr = buf
	if err := cmd.Start(); err != nil {
		p.t.Fatal(err)
	}
	p.mu.Lock()
	p.cmd, p.stderr = cmd, buf
	p.mu.Unlock()
	go func() {
		err := cmd.Wait()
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
// crash whose file system is synced before the restart).
func (p *proc) kill() {
	p.mu.Lock()
	cmd := p.cmd
	p.cmd = nil
	p.mu.Unlock()
	if cmd != nil {
		cmd.Process.Kill()
	}
}

func env(d Deployment, dir string) []string {
	return []string{"KVSIMPLE_ADDRS=" + strings.Join(d.Replicas, ","),
		"KVSIMPLE_VOTERS=" + strconv.FormatUint(d.Voters, 10), "KVSIMPLE_DIR=" + dir,
		"KVSIMPLE_RECONFIGURERS=" + strconv.FormatUint(d.Reconfigurers, 10)}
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

// run runs deployment d for real: its replicas, crashed (killed) and restarted at random, its
// reconfiguration clients, and the checker, which must return (every Get and Read compared,
// none differing from the latest Put); then the replicas must hold the checker's last writes.
// It reports whether the configuration changed while the checker ran (when it can: with
// reconfiguration clients and more than one replica) and whether a replica crashed then (with
// more than one replica).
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
	var reconfs []*proc
	for i := uint64(0); i < d.Reconfigurers; i++ {
		p := &proc{t: t, env: append(env(d, ""), "KVSIMPLE_ROLE=reconfigure")}
		p.start()
		reconfs = append(reconfs, p)
	}
	defer func() {
		for _, p := range append(replicas, reconfs...) {
			p.kill()
		}
	}()

	// the configurations the replicas report, polled
	var mu sync.Mutex
	confs := map[string]bool{}
	stop := make(chan struct{})
	var wg sync.WaitGroup
	wg.Add(2)
	go func() {
		defer wg.Done()
		for {
			select {
			case <-stop:
				return
			case <-time.After(10 * time.Millisecond):
			}
			if s, ok := status(randomReplica(d)); ok {
				mu.Lock()
				confs[confKey(s)] = true
				mu.Unlock()
			}
		}
	}()
	// crashes: a random replica killed, restarted 50ms later
	var crashes atomic.Uint64
	go func() {
		defer wg.Done()
		for {
			select {
			case <-stop:
				return
			case <-time.After(time.Duration(100+rand.Intn(200)) * time.Millisecond):
			}
			if len(replicas) == 1 && rand.Intn(2) == 0 {
				continue
			}
			p := replicas[rand.Intn(len(replicas))]
			p.kill()
			time.Sleep(50 * time.Millisecond)
			p.start()
			crashes.Add(1)
		}
	}()

	// with reconfiguration clients and more than one replica, wait for a first change, so that
	// the checker's operations run while the configuration changes
	changing := d.Reconfigurers > 0 && len(d.Replicas) > 1
	for start := time.Now(); changing; {
		mu.Lock()
		n := len(confs)
		mu.Unlock()
		if n > 1 {
			break
		}
		if time.Since(start) > time.Minute {
			t.Fatal("no configuration change in a minute")
		}
		time.Sleep(10 * time.Millisecond)
	}
	mu.Lock()
	confsBefore := len(confs)
	mu.Unlock()
	crashesBefore := crashes.Load()

	done := make(chan any)
	go func() {
		defer func() { done <- recover() }()
		Check(d)
	}()
	select {
	case r := <-done:
		if r != nil {
			t.Fatalf("Check panicked: %v", r)
		}
	case <-time.After(5 * time.Minute):
		t.Fatal("Check not done in 5 minutes")
	}
	close(stop)
	wg.Wait()

	mu.Lock()
	confsDuring := len(confs) - confsBefore
	mu.Unlock()
	crashesDuring := crashes.Load() - crashesBefore
	t.Logf("%d replicas, %d voters, %d reconfigurers: %d configurations seen, %d new while checking; %d crashes, %d while checking",
		len(d.Replicas), d.Voters, d.Reconfigurers, len(confs), confsDuring, crashes.Load(), crashesDuring)
	// the checker's writes reached the replicas
	for start := time.Now(); ; {
		s, ok := status(randomReplica(d))
		if ok && s.Contents["x"] == "3" && s.Contents["y"] == "4" {
			break
		}
		if time.Since(start) > time.Minute {
			t.Fatal("no replica holds the checker's last writes")
		}
		time.Sleep(10 * time.Millisecond)
	}
	return (!changing || confsDuring > 0) && (len(d.Replicas) == 1 || crashesDuring > 0)
}

// TestDeployment runs real deployments (non-vacuity of the top-level theorem): kvraft's
// replicas crashing and restarting, reconfiguration clients, and the checker, which returns,
// having compared every Get and Read with the latest Put, while the configuration changes and
// replicas crash.
func TestDeployment(t *testing.T) {
	for _, c := range []struct{ n, voters, reconf int }{
		{1, 1, 1}, {3, 3, 1}, {3, 1, 2}, {5, 3, 3},
	} {
		t.Run(fmt.Sprintf("%d-%d-%d", c.n, c.voters, c.reconf), func(t *testing.T) {
			// a checker that is done before a change or a crash proves nothing about them:
			// run fresh deployments until one has both while the checker runs
			for try := 0; ; try++ {
				if try == 20 {
					t.Fatal("no run had a configuration change and a crash while the checker ran")
				}
				if run(t, Deployment{Replicas: addrs(c.n), Voters: uint64(c.voters), Dir: "/unused",
					Reconfigurers: uint64(c.reconf)}) || t.Failed() {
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
		{Replicas: as, Voters: 3, Dir: "/var/lib/kvsimple", Reconfigurers: 2},
		{Replicas: as, Voters: 1, Dir: "", Reconfigurers: 0},
		{Replicas: as[:1], Voters: 1, Dir: "d", Reconfigurers: 1 << 40},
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
// (a correct, unreplicated store), except that, if broken, it ignores every second Put of a key
// (it answers it but keeps the old value).
type fakeStore struct {
	broken bool
	mu     sync.Mutex
	kv     map[string]string
	puts   map[string]int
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
			if p[8] == kvraft.OpPut {
				f.puts[key]++
				if !f.broken || f.puts[key]%2 == 1 {
					f.kv[key] = val
				}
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

// checkFake runs Check against fake replicas serving one fakeStore and returns what it panicked
// with (nil if it returned).
func checkFake(t *testing.T, broken bool) (r any) {
	f := &fakeStore{broken: broken, kv: map[string]string{}, puts: map[string]int{}, seen: map[string]string{}}
	d := Deployment{Replicas: addrs(3), Voters: 3, Dir: "/unused"}
	for _, a := range d.Replicas {
		defer f.serve(t, a).Close()
	}
	defer func() { r = recover() }()
	Check(d)
	return nil
}

// TestBrokenStore shows that the checker's assertions bite: against a store that loses every
// second Put of a key, Check panics; against the same fake store unbroken, it returns (so the
// panic is the store's fault, not the fake's).
func TestBrokenStore(t *testing.T) {
	if r := checkFake(t, false); r != nil {
		t.Fatalf("Check panicked against a correct store: %v", r)
	}
	r := checkFake(t, true)
	if r == nil {
		t.Fatal("Check returned against a store that loses writes")
	}
	t.Logf("Check panicked, as it should: %v", r)
}

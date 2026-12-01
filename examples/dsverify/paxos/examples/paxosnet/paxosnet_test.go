package paxosnet

import (
	"fmt"
	"net"
	"os"
	"os/exec"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/anishathalye/porcupine"
	"github.com/goose-lang/primitive"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
)

// rnd is a number below n, at random.
func rnd(n uint64) uint64 {
	return primitive.RandomUint64() % n
}

// A test deployment's machines listen on loopback addresses (127.0.0.0/8 is all loopback on
// Linux, so no network namespace is needed): every address at 127.<a>.<b>.<c>:<p> for random a, b,
// c and a port p in 1024-32767 (outside Linux's ephemeral range, which AddrOk refuses).

// addrGen hands out distinct addresses; with free set, only ones whose port can be listened on.
type addrGen struct {
	seen map[string]bool
	free bool
}

func newAddrGen(free bool) *addrGen {
	return &addrGen{seen: map[string]bool{}, free: free}
}

// ok reserves a, if it is new (and, with free, can be listened on).
func (g *addrGen) ok(a string) bool {
	if g.seen[a] {
		return false
	}
	if g.free {
		l, err := net.Listen("tcp", a)
		if err != nil {
			return false
		}
		l.Close()
	}
	g.seen[a] = true
	return true
}

// any is a new address on a random loopback host.
func (g *addrGen) any() string {
	for {
		a := fmt.Sprintf("127.%d.%d.%d:%d", 1+rnd(254), rnd(256), 1+rnd(254), 1024+rnd(32768-1024))
		if g.ok(a) {
			return a
		}
	}
}

// randomDeployment is a deployment of na acceptors, nl learners and nc clients at random
// addresses (see above); with free, addresses that can be listened on now.
func randomDeployment(na, nl, nc uint64, free bool) Deployment {
	g := newAddrGen(free)
	var d Deployment
	for i := uint64(0); i < na; i++ {
		d.Acceptors = append(d.Acceptors, g.any())
	}
	for j := uint64(0); j < nl; j++ {
		d.Learners = append(d.Learners, g.any())
	}
	for c := uint64(0); c < nc; c++ {
		d.Clients = append(d.Clients, ClientAddrs{Paxos: g.any(), Serve: g.any()})
	}
	return d
}

// clone is a copy of d whose slices f may change.
func clone(d Deployment) Deployment {
	return Deployment{Acceptors: append([]string(nil), d.Acceptors...),
		Learners: append([]string(nil), d.Learners...),
		Clients:  append([]ClientAddrs(nil), d.Clients...)}
}

// TestWellFormed: WellFormed accepts random deployments of every size within the bounds (1 to
// MaxAcceptors acceptors, 0 to MaxLearners learners, 1 to MaxClients clients), the corners and
// ExampleDeployment, and refuses each kind of malformed one (a size out of the bounds, a repeated
// address, an invalid one).
func TestWellFormed(t *testing.T) {
	if !WellFormed(ExampleDeployment()) {
		t.Fatalf("ExampleDeployment is not well formed")
	}
	if got := PaxosAddrs(ExampleDeployment()); len(got) != 9 || got[0] != "127.0.0.1:7401" ||
		got[3] != "127.0.0.1:7404" || got[8] != "127.0.0.1:7409" {
		t.Errorf("ExampleDeployment's paxos addresses are not the old ones: %v", got)
	}
	for k := 0; k < 200; k++ {
		na, nl, nc := 1+rnd(MaxAcceptors), rnd(MaxLearners+1), 1+rnd(MaxClients)
		if k%2 == 0 {
			na, nl, nc = 1+rnd(8), rnd(8), 1+rnd(8)
		}
		if d := randomDeployment(na, nl, nc, false); !WellFormed(d) {
			t.Fatalf("a random deployment (%d acceptors, %d learners, %d clients) is not well formed: %v",
				na, nl, nc, d)
		}
	}
	for _, s := range [][3]uint64{{1, 0, 1}, {MaxAcceptors, 0, 1}, {1, MaxLearners, 1}, {1, 0, MaxClients},
		{MaxAcceptors, MaxLearners, MaxClients}} {
		if d := randomDeployment(s[0], s[1], s[2], false); !WellFormed(d) {
			t.Errorf("%v (acceptors, learners, clients) refused", s)
		}
	}
	for _, s := range [][3]uint64{{0, 1, 1}, {1, 1, 0}, {MaxAcceptors + 1, 1, 1}, {1, MaxLearners + 1, 1},
		{1, 1, MaxClients + 1}} {
		if d := randomDeployment(s[0], s[1], s[2], false); WellFormed(d) {
			t.Errorf("%v (acceptors, learners, clients) passed", s)
		}
	}
	d := randomDeployment(3, 2, 2, false)
	bad := func(f func(*Deployment)) Deployment {
		b := clone(d)
		f(&b)
		return b
	}
	for name, b := range map[string]Deployment{
		"two acceptors' addresses the same":    bad(func(b *Deployment) { b.Acceptors[2] = b.Acceptors[0] }),
		"a learner's address an acceptor's":    bad(func(b *Deployment) { b.Learners[1] = b.Acceptors[1] }),
		"a client's paxos address a learner's": bad(func(b *Deployment) { b.Clients[0].Paxos = b.Learners[0] }),
		"a client's two addresses the same":    bad(func(b *Deployment) { b.Clients[1].Serve = b.Clients[1].Paxos }),
		"two clients' addresses the same":      bad(func(b *Deployment) { b.Clients[1].Serve = b.Clients[0].Serve }),
		"a serve address an acceptor's":        bad(func(b *Deployment) { b.Clients[0].Serve = b.Acceptors[2] }),
		"an ephemeral port":                    bad(func(b *Deployment) { b.Acceptors[0] = "127.0.0.9:40000" }),
		"no port":                              bad(func(b *Deployment) { b.Clients[0].Serve = "127.0.0.9" }),
		"a host name":                          bad(func(b *Deployment) { b.Learners[1] = "localhost:7701" }),
		"a leading zero":                       bad(func(b *Deployment) { b.Clients[0].Paxos = "127.0.09.1:7700" }),
		"port zero":                            bad(func(b *Deployment) { b.Acceptors[1] = "127.0.0.9:0" }),
		"the empty address":                    bad(func(b *Deployment) { b.Learners[0] = "" }),
		"an octet above 255":                   bad(func(b *Deployment) { b.Acceptors[1] = "127.0.256.1:7700" }),
		"a class E address":                    bad(func(b *Deployment) { b.Clients[1].Paxos = "240.0.0.1:7700" }),
	} {
		if WellFormed(b) {
			t.Errorf("%s: passed (%v)", name, b)
		}
	}
}

// TestGen: the clients' proposals are different values, the first four the old "v1".."v4".
func TestGen(t *testing.T) {
	seen := map[string]bool{}
	for c := 0; c < int(MaxClients); c++ {
		v := Gen(c).(string)
		if seen[v] {
			t.Fatalf("Gen(%d) = %q repeats", c, v)
		}
		seen[v] = true
	}
	for c, v := range []string{"v1", "v2", "v3", "v4"} {
		if Gen(c) != v {
			t.Errorf("Gen(%d) = %v, want %q", c, Gen(c), v)
		}
	}
}

// TestBadDeployment: on a malformed deployment, or an index that is no machine's, every program
// returns at once (the theorem's malformed deployments: each machine stops after its check).
func TestBadDeployment(t *testing.T) {
	good := randomDeployment(3, 2, 2, false)
	malformed := clone(good)
	malformed.Clients[0].Serve = good.Acceptors[0]
	done := make(chan string, 16)
	runs := 0
	run := func(name string, f func()) {
		runs++
		go func() { f(); done <- name }()
	}
	run("Orch(malformed)", func() { Orch(malformed) })
	run("Acceptor(malformed, 0)", func() { Acceptor(malformed, 0) })
	run("Learner(malformed, 0)", func() { Learner(malformed, 0) })
	run("Client(malformed, 0)", func() { Client(malformed, 0) })
	run("Orch(empty)", func() { Orch(Deployment{}) })
	run("Acceptor(empty, 0)", func() { Acceptor(Deployment{}, 0) })
	run("Acceptor(good, 3)", func() { Acceptor(good, 3) })
	run("Learner(good, 2)", func() { Learner(good, 2) })
	run("Client(good, 2)", func() { Client(good, 2) })
	for k := 0; k < runs; k++ {
		select {
		case <-done:
		case <-time.After(5 * time.Second):
			t.Fatalf("a program did not return on a malformed deployment or a bad index")
		}
	}
}

// The variables a child of TestDeployment reads.
const (
	childVar = "PAXOSNET_CHILD" // "1": this process is a run's child
	runsVar  = "PAXOSNET_RUNS"  // how many runs TestDeployment makes (default 8)
	parVar   = "PAXOSNET_PAR"   // how many runs at once (default 4)
	naVar    = "PAXOSNET_NA"    // a child's number of acceptors (run i: 1 + i % runMaxAcceptors)
	nlVar    = "PAXOSNET_NL"    // a child's number of learners plus one (run i: 1 + i % (runMaxLearners+1))
)

// runMaxAcceptors, runMaxLearners and runMaxClients bound a run's deployment (all its machines in
// one process).
const (
	runMaxAcceptors = 7
	runMaxLearners  = 3
	runMaxClients   = 6
)

func envInt(name string, def int) int {
	if v, err := strconv.Atoi(os.Getenv(name)); err == nil && v > 0 {
		return v
	}
	return def
}

// TestDeployment (the non-vacuity test) makes PAXOSNET_RUNS runs, each of a random well-formed
// deployment, each in a child process of its own (the acceptors and learners never stop, and hold
// their ports), run i with 1 + i % runMaxAcceptors acceptors and i % (runMaxLearners+1) learners:
// porcupine must accept every history; every run with a learner must answer some proposal (no
// machine stuck at its start); over the runs, deployments of 1 acceptor, of more than 2, and of no
// learner must run.
func TestDeployment(t *testing.T) {
	if os.Getenv(childVar) != "" {
		t.Skip("a child runs TestDeploymentRun only")
	}
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	runs, par := envInt(runsVar, 8), envInt(parVar, 4)
	totals := map[string]int{}
	var mu sync.Mutex
	sem := make(chan bool, par)
	var wg sync.WaitGroup
	for i := 0; i < runs; i++ {
		wg.Add(1)
		sem <- true
		go func(i int) {
			defer wg.Done()
			defer func() { <-sem }()
			cmd := exec.Command(exe, "-test.run=^TestDeploymentRun$", "-test.v", "-test.count=1")
			cmd.Env = append(os.Environ(), childVar+"=1",
				fmt.Sprintf("%s=%d", naVar, 1+i%runMaxAcceptors),
				fmt.Sprintf("%s=%d", nlVar, 1+i%(runMaxLearners+1)))
			out, err := cmd.CombinedOutput()
			mu.Lock()
			defer mu.Unlock()
			if err != nil {
				t.Errorf("run %d: %v\n%s", i, err, tail(out))
				return
			}
			for _, l := range strings.Split(string(out), "\n") {
				if k := strings.Index(l, "paxosnet-count "); k >= 0 {
					f := strings.Fields(l[k:])
					if len(f) == 3 {
						n, _ := strconv.Atoi(f[2])
						totals[f[1]] += n
					}
				}
			}
		}(i)
	}
	wg.Wait()
	t.Logf("over %d runs: %v", runs, totals)
	if totals["answered"] == 0 {
		t.Errorf("no proposal answered over %d runs", runs)
	}
	if runs >= 8 && (totals["nA=1"] == 0 || totals["nA>2"] == 0 || totals["nL=0"] == 0) {
		t.Errorf("over %d runs, no deployment of 1 acceptor, of more than 2, or of no learner: %v", runs, totals)
	}
}

// tail is the last lines of a child's output (paxos logs every step).
func tail(out []byte) string {
	ls := strings.Split(string(out), "\n")
	if len(ls) > 40 {
		ls = ls[len(ls)-40:]
	}
	return strings.Join(ls, "\n")
}

// TestDeploymentRun is one run of a random deployment (its sizes from the environment, 1 to
// runMaxClients clients, at addresses free now), in this process (a child of TestDeployment): its
// acceptors, learners and client machines (Acceptor(d, i), Learner(d, j) and Client(d, c), as the
// theorem's machines run them), then the orchestrator's steps (Orch's, with remote.Run in place of
// remote.Check, at Ops operations per client, with the answered operations counted).
func TestDeploymentRun(t *testing.T) {
	if os.Getenv(childVar) == "" {
		t.Skip("run by TestDeployment, in a process of its own")
	}
	na := uint64(envInt(naVar, 1+int(rnd(runMaxAcceptors))))
	nl := uint64(envInt(nlVar, 1+int(rnd(runMaxLearners+1))) - 1)
	d := randomDeployment(na, nl, 1+rnd(runMaxClients), true)
	if !WellFormed(d) {
		t.Fatalf("a random deployment is not well formed: %v", d)
	}
	for i := uint64(0); i < na; i++ {
		go Acceptor(d, i)
	}
	for j := uint64(0); j < nl; j++ {
		go Learner(d, j)
	}
	for c := uint64(0); c < uint64(len(d.Clients)); c++ {
		go Client(d, c)
	}
	time.Sleep(500 * time.Millisecond)
	var answered atomic.Int64
	cdc := Codec()
	dec := cdc.DecOut
	cdc.DecOut = func(b []byte) (any, bool) {
		o, ok := dec(b)
		if ok && !o.(Out).Unknown {
			answered.Add(1)
		}
		return o, ok
	}
	if r := remote.Run(Model(), serveAddrs(d), cdc, Gen, int(Ops), attempt(), 0); r != porcupine.Ok {
		t.Fatalf("porcupine: %v (deployment %v)", r, d)
	}
	if nl > 0 && answered.Load() == 0 {
		t.Fatalf("no proposal answered (deployment %v)", d)
	}
	nk := "nA>2"
	if na == 1 {
		nk = "nA=1"
	} else if na == 2 {
		nk = "nA=2"
	}
	fmt.Printf("paxosnet-count %s 1\n", nk)
	fmt.Printf("paxosnet-count nL=%d 1\n", nl)
	fmt.Printf("paxosnet-count clients=%d 1\n", len(d.Clients))
	fmt.Printf("paxosnet-count proposals %d\n", len(d.Clients))
	fmt.Printf("paxosnet-count answered %d\n", answered.Load())
}

// TestControlDisagree (the negative control): client machines that each answer their own
// proposal as decided, as a register without agreement would, are caught.
func TestControlDisagree(t *testing.T) {
	var addrs []string
	for c := 0; c < 4; c++ {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		addrs = append(addrs, l.Addr().String())
		l.Close()
	}
	own := func(sys any, in any) any { return Out{V: in.(string)} }
	for c := range addrs {
		go remote.ServeClient(c, addrs[c], func(int) any { return nil }, own, Codec(), attempt())
	}
	time.Sleep(200 * time.Millisecond)
	if r := remote.Run(Model(), addrs, Codec(), Gen, int(Ops), attempt(), 0); r != porcupine.Illegal {
		t.Fatalf("porcupine: %v, want Illegal", r)
	}
}

// TestModel checks the model's verdicts on small histories.
func TestModel(t *testing.T) {
	m := Model()
	call := func(c int, in string, o Out, t0, t1 int64) porcupine.Operation {
		return porcupine.Operation{ClientId: c, Input: in, Output: o, Call: t0, Return: t1}
	}
	cases := []struct {
		name string
		h    []porcupine.Operation
		ok   bool
	}{
		{"one", []porcupine.Operation{call(0, "a", Out{V: "a"}, 0, 1)}, true},
		{"other", []porcupine.Operation{call(0, "a", Out{V: "b"}, 0, 1)}, false},
		{"agree", []porcupine.Operation{call(0, "a", Out{V: "b"}, 0, 3),
			call(1, "b", Out{V: "b"}, 1, 2)}, true},
		{"disagree", []porcupine.Operation{call(0, "a", Out{V: "a"}, 0, 1),
			call(1, "b", Out{V: "b"}, 2, 3)}, false},
		{"pending", []porcupine.Operation{call(0, "a", Out{Unknown: true}, 0, 1),
			call(1, "b", Out{V: "a"}, 2, 3)}, true},
		{"late", []porcupine.Operation{call(0, "a", Out{V: "b"}, 0, 1),
			call(1, "b", Out{Unknown: true}, 2, 3)}, false},
	}
	for _, tc := range cases {
		if got := porcupine.CheckOperations(m, tc.h); got != tc.ok {
			t.Errorf("%s: got %v, want %v", tc.name, got, tc.ok)
		}
	}
}

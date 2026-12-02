package epaxosnet

import (
	"bytes"
	"fmt"
	"io"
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
// Linux, so no network namespace is needed): every address at 127.<a>.<b>.<c> for random a, b,
// c, each at a port of its own, 1024-31767 (outside Linux's ephemeral range, which AddrOk
// refuses, and so is a replica's net/rpc port, 1000 above).

// addrGen hands out distinct addresses at distinct ports; with free set, only ones that can be
// listened on (the master's: on every local address, as master.Run listens).
type addrGen struct {
	ports map[uint64]bool
	free  bool
}

func newAddrGen(free bool) *addrGen {
	return &addrGen{ports: map[uint64]bool{}, free: free}
}

// listens says whether a can be listened on now.
func listens(a string) bool {
	l, err := net.Listen("tcp", a)
	if err != nil {
		return false
	}
	l.Close()
	return true
}

// addr is a new address on a random loopback host at a new port; with rpc, one whose net/rpc
// address (RPCAddr) is new too.
func (g *addrGen) addr(rpc bool) string {
	for {
		p := 1024 + rnd(31767-1024)
		a := fmt.Sprintf("127.%d.%d.%d:%d", 1+rnd(254), rnd(256), 1+rnd(254), p)
		if g.ports[p] || (rpc && g.ports[p+RPCOff]) {
			continue
		}
		if g.free && (!listens(a) || (rpc && !listens(RPCAddr(a)))) {
			continue
		}
		g.ports[p] = true
		if rpc {
			g.ports[p+RPCOff] = true
		}
		return a
	}
}

// master is a new address for the master: one whose port can be listened on, on every local
// address, with free.
func (g *addrGen) master() string {
	for {
		a := g.addr(false)
		if !g.free || listens(fmt.Sprintf(":%d", port(a))) {
			return a
		}
	}
}

// randomReplicas is a random number of replicas WellFormed accepts (odd, MinReplicas to
// MaxReplicas), or EPAXOSNET_REPLICAS if set.
func randomReplicas() uint64 {
	if n := envInt(nrepVar, 0); n > 0 {
		return uint64(n)
	}
	return MinReplicas + 2*rnd((MaxReplicas-MinReplicas)/2+1)
}

// randomDeployment is a deployment of n replicas and m clients at random addresses (see above);
// with free, addresses that can be listened on now.
func randomDeployment(n, m uint64, free bool) Deployment {
	g := newAddrGen(free)
	d := Deployment{Master: g.master()}
	for i := uint64(0); i < n; i++ {
		d.Replicas = append(d.Replicas, g.addr(true))
	}
	for c := uint64(0); c < m; c++ {
		d.Clients = append(d.Clients, g.addr(false))
	}
	return d
}

// clone is a copy of d whose slices f may change.
func clone(d Deployment) Deployment {
	return Deployment{Master: d.Master, Replicas: append([]string(nil), d.Replicas...),
		Clients: append([]string(nil), d.Clients...)}
}

// encode and decode carry a deployment to a machine's process (EPAXOSNET_DEPLOY).
func encode(d Deployment) string {
	return d.Master + ";" + strings.Join(d.Replicas, ",") + ";" + strings.Join(d.Clients, ",")
}

func decode(s string) Deployment {
	f := strings.Split(s, ";")
	return Deployment{Master: f[0], Replicas: strings.Split(f[1], ","), Clients: strings.Split(f[2], ",")}
}

// The variables TestDeployment's processes read.
const (
	nodeVar   = "EPAXOSNET_NODE"     // a server machine's process: "m" the master, "r<i>" replica i
	deployVar = "EPAXOSNET_DEPLOY"   // its deployment (encode)
	childVar  = "EPAXOSNET_CHILD"    // "1": this process is a run's (TestDeploymentRun)
	runsVar   = "EPAXOSNET_RUNS"     // how many runs TestDeployment makes (default 3)
	parVar    = "EPAXOSNET_PAR"      // how many runs at once (default 3)
	nrepVar   = "EPAXOSNET_REPLICAS" // the runs' number of replicas (default: random, randomReplicas)
)

// runMaxClients bounds a run's number of clients.
const runMaxClients = 12

// TestMain runs a server machine's program in a process of its own (net/rpc's DefaultServer and
// net/http's DefaultServeMux are per process, as on the machines), in place of the tests.
func TestMain(m *testing.M) {
	if id := os.Getenv(nodeVar); id != "" {
		d := decode(os.Getenv(deployVar))
		if id == "m" {
			Master(d)
		} else {
			i, err := strconv.ParseUint(id[1:], 10, 64)
			if err != nil {
				panic(err)
			}
			Replica(d, i)
		}
		os.Exit(0)
	}
	os.Exit(m.Run())
}

// TestWellFormed: WellFormed accepts random deployments of 3, 5 or 7 replicas and 1 to a few
// hundred clients and ExampleDeployment, and refuses each kind of malformed one.
func TestWellFormed(t *testing.T) {
	if !WellFormed(ExampleDeployment()) {
		t.Fatalf("ExampleDeployment is not well formed")
	}
	for k := 0; k < 300; k++ {
		m := 1 + rnd(16)
		if k%10 == 0 {
			m = 1 + rnd(1000)
		}
		n := randomReplicas()
		if d := randomDeployment(n, m, false); !WellFormed(d) {
			t.Fatalf("a random deployment (%d replicas, %d clients) is not well formed: %v", n, m, d)
		}
	}
	for n := uint64(0); n <= 12; n++ {
		ok := n%2 == 1 && MinReplicas <= n && n <= MaxReplicas
		if WellFormed(randomDeployment(n, 2, false)) != ok {
			t.Errorf("%d replicas: WellFormed %v, want %v", n, !ok, ok)
		}
	}
	if d := randomDeployment(5, 0, false); WellFormed(d) {
		t.Errorf("0 clients passed")
	}
	d := randomDeployment(5, 3, false)
	d.Master = "127.0.0.1:7501"
	d.Replicas = []string{"127.0.0.1:7502", "127.0.0.2:7503", "127.0.0.3:7504", "127.0.0.4:7505", "127.0.0.5:7506"}
	if !WellFormed(d) {
		t.Fatalf("the base deployment is not well formed: %v", d)
	}
	bad := func(f func(*Deployment)) Deployment {
		b := clone(d)
		f(&b)
		return b
	}
	for name, b := range map[string]Deployment{
		"four replicas": bad(func(b *Deployment) { b.Replicas = b.Replicas[:4] }),
		"six replicas":  bad(func(b *Deployment) { b.Replicas = append(b.Replicas, "127.0.0.6:7507") }),
		"nine replicas": bad(func(b *Deployment) {
			b.Replicas = append(b.Replicas, "127.0.0.6:7507", "127.0.0.7:7508", "127.0.0.8:7509", "127.0.0.9:7510")
		}),
		"no client":                              bad(func(b *Deployment) { b.Clients = nil }),
		"two replicas' addresses the same":       bad(func(b *Deployment) { b.Replicas[2] = b.Replicas[0] }),
		"a client's address a replica's":         bad(func(b *Deployment) { b.Clients[1] = b.Replicas[2] }),
		"a client's address the master's":        bad(func(b *Deployment) { b.Clients[0] = b.Master }),
		"a client at a replica's net/rpc":        bad(func(b *Deployment) { b.Clients[0] = RPCAddr(b.Replicas[1]) }),
		"a replica at another's net/rpc":         bad(func(b *Deployment) { b.Replicas[4] = "127.0.0.1:8502" }),
		"two clients' addresses the same":        bad(func(b *Deployment) { b.Clients[1] = b.Clients[0] }),
		"the master's port on another host":      bad(func(b *Deployment) { b.Clients[0] = "127.0.0.9:7501" }),
		"the master's port a net/rpc port":       bad(func(b *Deployment) { b.Master = "127.0.0.9:8503" }),
		"a net/rpc port ephemeral":               bad(func(b *Deployment) { b.Replicas[1] = "127.0.0.2:32000" }),
		"a net/rpc port above 65535":             bad(func(b *Deployment) { b.Replicas[1] = "127.0.0.2:65000" }),
		"an ephemeral port":                      bad(func(b *Deployment) { b.Clients[0] = "127.0.0.9:40000" }),
		"no port":                                bad(func(b *Deployment) { b.Clients[0] = "127.0.0.9" }),
		"a host name":                            bad(func(b *Deployment) { b.Clients[1] = "localhost:7701" }),
		"a leading zero":                         bad(func(b *Deployment) { b.Replicas[3] = "127.0.09.1:7700" }),
		"port zero":                              bad(func(b *Deployment) { b.Clients[2] = "127.0.0.9:0" }),
		"a wildcard master address":              bad(func(b *Deployment) { b.Master = ":7501" }),
		"a master address on every interface":    bad(func(b *Deployment) { b.Master = "0.0.0.0:7501" }),
		"a replica at a broadcast-class address": bad(func(b *Deployment) { b.Replicas[0] = "224.0.0.1:7502" }),
	} {
		if WellFormed(b) {
			t.Errorf("%s: passed (%v)", name, b)
		}
	}
}

// TestBadDeployment: on a malformed deployment, or an index that is no machine's, every program
// returns at once (the theorem's malformed deployments: each machine stops after its check).
func TestBadDeployment(t *testing.T) {
	good := randomDeployment(randomReplicas(), 2, false)
	malformed := clone(good)
	malformed.Clients[0] = good.Replicas[0]
	done := make(chan string, 8)
	run := func(name string, f func()) {
		go func() { f(); done <- name }()
	}
	run("Orch(malformed)", func() { Orch(malformed) })
	run("Master(malformed)", func() { Master(malformed) })
	run("Replica(malformed, 0)", func() { Replica(malformed, 0) })
	run("Client(malformed, 0)", func() { Client(malformed, 0) })
	run("Replica(good, len(good.Replicas))", func() { Replica(good, uint64(len(good.Replicas))) })
	run("Client(good, 2)", func() { Client(good, 2) })
	for k := 0; k < 6; k++ {
		select {
		case <-done:
		case <-time.After(5 * time.Second):
			t.Fatalf("a program did not return on a malformed deployment")
		}
	}
}

func envInt(name string, def int) int {
	if v, err := strconv.Atoi(os.Getenv(name)); err == nil && v > 0 {
		return v
	}
	return def
}

// TestDeployment (the non-vacuity test) makes EPAXOSNET_RUNS runs (TestDeploymentRun), each of a
// random well-formed deployment, each in a child process of its own: porcupine must accept every
// history and every operation be answered, and over the runs puts, gets and scans must be
// answered and some get or scan find a value. Each run takes about half a minute (StartMs, then
// the operations).
func TestDeployment(t *testing.T) {
	if os.Getenv(childVar) != "" {
		t.Skip("a child runs TestDeploymentRun only")
	}
	if testing.Short() {
		t.Skip("each run takes about half a minute")
	}
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	runs, par := envInt(runsVar, 3), envInt(parVar, 3)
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
			cmd.Env = append(os.Environ(), childVar+"=1")
			out, err := cmd.CombinedOutput()
			mu.Lock()
			defer mu.Unlock()
			if err != nil {
				t.Errorf("run %d: %v\n%s", i, err, out)
				return
			}
			for _, l := range strings.Split(string(out), "\n") {
				if k := strings.Index(l, "epaxosnet-count "); k >= 0 {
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
	for _, k := range []string{"put", "get", "scan", "found"} {
		if totals[k] == 0 {
			t.Errorf("no %s answered over %d runs", k, runs)
		}
	}
}

// TestDeploymentRun is one run of a random deployment (3, 5 or 7 replicas, 1 to runMaxClients
// clients, at addresses free now), in this process (a child of TestDeployment): the master and
// each replica a process of its own (Master(d), Replica(d, i): this test binary run again,
// TestMain), the client machines in this process (Client(d, c)), as the theorem's machines run
// them, then the orchestrator's steps (Orch's, with remote.Run in place of remote.Check, at Ops
// operations per client, with the answered operations counted); no machine may end meanwhile.
func TestDeploymentRun(t *testing.T) {
	if os.Getenv(childVar) == "" {
		t.Skip("run by TestDeployment, in a process of its own")
	}
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	d := randomDeployment(randomReplicas(), 1+rnd(runMaxClients), true)
	if !WellFormed(d) {
		t.Fatalf("a random deployment is not well formed: %v", d)
	}
	type exit struct {
		id  string
		out string
	}
	nodes := []string{"m"}
	for i := range d.Replicas {
		nodes = append(nodes, fmt.Sprintf("r%d", i))
	}
	exited := make(chan exit, len(nodes))
	var cmds []*exec.Cmd
	defer func() {
		for _, cmd := range cmds {
			cmd.Process.Kill()
		}
	}()
	for _, id := range nodes {
		cmd := exec.Command(exe, "-test.run=^$")
		cmd.Dir = t.TempDir()
		cmd.Env = append(os.Environ(), nodeVar+"="+id, deployVar+"="+encode(d))
		var out bytes.Buffer
		cmd.Stdout = io.Discard
		cmd.Stderr = &out
		if err := cmd.Start(); err != nil {
			t.Fatal(err)
		}
		cmds = append(cmds, cmd)
		go func(id string) {
			cmd.Wait()
			exited <- exit{id, out.String()}
		}(id)
	}
	for c := range d.Clients {
		go Client(d, uint64(c))
	}
	// The client machines listen (a call is one attempt: a refused one is an unknown outcome).
	for _, a := range d.Clients {
		for {
			c, err := net.Dial("tcp", a)
			if err == nil {
				c.Close()
				break
			}
			time.Sleep(50 * time.Millisecond)
		}
	}
	counts := map[string]*atomic.Int64{"put": {}, "get": {}, "scan": {}, "found": {}}
	var known atomic.Int64
	cdc := Codec()
	dec := cdc.DecOut
	cdc.DecOut = func(b []byte) (any, bool) {
		o, ok := dec(b)
		if ok && !o.(Out).Unknown {
			known.Add(1)
			if o.(Out).V != "" {
				counts["found"].Add(1)
			}
		}
		return o, ok
	}
	enc := cdc.EncIn
	cdc.EncIn = func(x any) []byte {
		switch x.(In).Op {
		case OpPut:
			counts["put"].Add(1)
		case OpGet:
			counts["get"].Add(1)
		default:
			counts["scan"].Add(1)
		}
		return enc(x)
	}
	if r := remote.Run(Model(), d.Clients, cdc, Gen, int(Ops), attempt(), 0); r != porcupine.Ok {
		t.Fatalf("porcupine: %v (deployment %v)", r, d)
	}
	if k, want := known.Load(), int64(len(d.Clients))*int64(Ops); k != want {
		t.Errorf("%d of %d operations answered (deployment %v)", k, want, d)
	}
	select {
	case e := <-exited:
		t.Fatalf("machine %s ended: %s", e.id, e.out)
	default:
	}
	fmt.Printf("epaxosnet-count clients=%d 1\n", len(d.Clients))
	fmt.Printf("epaxosnet-count replicas=%d 1\n", len(d.Replicas))
	fmt.Printf("epaxosnet-count answered %d\n", known.Load())
	for k, v := range counts {
		fmt.Printf("epaxosnet-count %s %d\n", k, v.Load())
	}
}

// TestControlPhantom (the negative control): client machines whose gets and scans return a value
// nobody put, as a store that invents values would, are caught.
func TestControlPhantom(t *testing.T) {
	var addrs []string
	for c := uint64(0); c < 10; c++ {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		addrs = append(addrs, l.Addr().String())
		l.Close()
	}
	phantom := func(sys any, in any) any {
		if in.(In).Op == OpPut {
			return Out{}
		}
		return Out{V: "phantom"}
	}
	for c := range addrs {
		go remote.ServeClient(c, addrs[c], func(int) any { return nil }, phantom, Codec(), attempt())
	}
	time.Sleep(200 * time.Millisecond)
	// every client's first operation a get or scan
	gen := func(c int) any {
		if uint64(c) < GetClients {
			return In{Op: OpGet, K: 0}
		}
		return In{Op: OpScan, K: 0, N: ScanN}
	}
	if r := remote.Run(Model(), addrs, Codec(), gen, int(Ops), attempt(), 0); r != porcupine.Illegal {
		t.Fatalf("porcupine: %v, want Illegal", r)
	}
}

// TestModel checks the model's verdicts on small histories.
func TestModel(t *testing.T) {
	m := Model()
	op := func(c int, in In, o Out, t0, t1 int64) porcupine.Operation {
		return porcupine.Operation{ClientId: c, Input: in, Output: o, Call: t0, Return: t1}
	}
	put := func(k uint64, v string) In { return In{Op: OpPut, K: k, V: v} }
	get := func(k uint64) In { return In{Op: OpGet, K: k} }
	scan := func(k, n uint64) In { return In{Op: OpScan, K: k, N: n} }
	unk := Out{Unknown: true}
	cases := []struct {
		name string
		h    []porcupine.Operation
		ok   bool
	}{
		{"empty get", []porcupine.Operation{op(0, get(0), Out{}, 0, 1)}, true},
		{"phantom", []porcupine.Operation{op(0, get(0), Out{V: "a"}, 0, 1)}, false},
		{"put get", []porcupine.Operation{op(0, put(0, "a"), Out{}, 0, 1),
			op(1, get(0), Out{V: "a"}, 2, 3)}, true},
		{"stale", []porcupine.Operation{op(0, put(0, "a"), Out{}, 0, 1),
			op(1, get(0), Out{}, 2, 3)}, false},
		{"pending seen", []porcupine.Operation{op(0, put(0, "a"), unk, 0, 1),
			op(1, get(0), Out{V: "a"}, 2, 3)}, true},
		{"pending unseen", []porcupine.Operation{op(0, put(0, "a"), unk, 0, 1),
			op(1, get(0), Out{}, 2, 3)}, true},
		{"pending once", []porcupine.Operation{op(0, put(0, "a"), unk, 0, 1),
			op(1, get(0), Out{V: "a"}, 2, 3), op(2, put(0, "b"), Out{}, 4, 5),
			op(1, get(0), Out{V: "a"}, 6, 7)}, false},
		{"pending late", []porcupine.Operation{op(0, put(0, "a"), unk, 0, 1),
			op(2, put(0, "b"), Out{}, 2, 3), op(1, get(0), Out{V: "a"}, 4, 5)}, true},
		{"scan", []porcupine.Operation{op(0, put(0, "a1"), Out{}, 0, 1),
			op(0, put(1, "b1"), Out{}, 2, 3), op(1, scan(0, 1), Out{V: "a1b1"}, 4, 5)}, true},
		{"scan order", []porcupine.Operation{op(0, put(0, "a1"), Out{}, 0, 1),
			op(0, put(1, "b1"), Out{}, 2, 3), op(1, scan(0, 1), Out{V: "b1a1"}, 4, 5)}, false},
		{"scan pending", []porcupine.Operation{op(0, put(1, "b1"), unk, 0, 1),
			op(1, scan(0, 1), Out{V: "b1"}, 2, 3), op(2, get(1), Out{V: "b1"}, 4, 5)}, true},
		{"scan gap", []porcupine.Operation{op(0, put(1, "b1"), Out{}, 0, 1),
			op(1, scan(0, 2), Out{V: "b1"}, 2, 3)}, true},
	}
	for _, tc := range cases {
		if got := porcupine.CheckOperations(m, tc.h); got != tc.ok {
			t.Errorf("%s: got %v, want %v", tc.name, got, tc.ok)
		}
	}
}

// TestCodec checks that inputs and outputs cross the remote wire.
func TestCodec(t *testing.T) {
	cd := Codec()
	for c := 0; c < 10; c++ {
		for j := 0; j < 20; j++ {
			in := Gen(c)
			got, ok := cd.DecIn(cd.EncIn(in))
			if !ok || got.(In) != in {
				t.Errorf("input %v: got %v, %v", in, got, ok)
			}
		}
	}
	for _, o := range []Out{{}, {Unknown: true}, {V: "v12v34"}} {
		got, ok := cd.DecOut(cd.EncOut(o))
		if !ok || got.(Out) != o {
			t.Errorf("output %v: got %v, %v", o, got, ok)
		}
	}
}

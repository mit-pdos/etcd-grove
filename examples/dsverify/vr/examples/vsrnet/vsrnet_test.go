package vsrnet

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
// Linux, so no network namespace is needed): server i's go-vsr address either on 127.0.0.1 at
// increasing ports, or on 127.(i+1).0.1 (go-vsr's order: by port on one IP, else by the IPs'
// first two bytes); every other address at 127.<a>.<b>.<c> for random a, b, c. Every port is
// 1024-32767 (outside Linux's ephemeral range, which AddrOk refuses).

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

func port() uint64 { return 1024 + rnd(32768-1024) }

// any is a new address on a random loopback host.
func (g *addrGen) any() string {
	for {
		a := fmt.Sprintf("127.%d.%d.%d:%d", 1+rnd(254), rnd(256), 1+rnd(254), port())
		if g.ok(a) {
			return a
		}
	}
}

// servers is n go-vsr addresses in go-vsr's order (n <= 255): on one IP at increasing ports,
// or on hosts 127.(i+1).0.1.
func (g *addrGen) servers(n uint64) []string {
	var as []string
	if rnd(2) == 0 {
		p := uint64(1024)
		for i := uint64(0); i < n; i++ {
			for {
				p += 1 + rnd(64)
				if a := fmt.Sprintf("127.0.0.1:%d", p); g.ok(a) {
					as = append(as, a)
					break
				}
			}
		}
		return as
	}
	for i := uint64(0); i < n; i++ {
		for {
			if a := fmt.Sprintf("127.%d.0.1:%d", i+1, port()); g.ok(a) {
				as = append(as, a)
				break
			}
		}
	}
	return as
}

// randomDeployment is a deployment of n servers and m clients at random addresses (see above);
// with free, addresses that can be listened on now.
func randomDeployment(n uint64, m uint64, free bool) Deployment {
	g := newAddrGen(free)
	var d Deployment
	for _, a := range g.servers(n) {
		d.Servers = append(d.Servers, ServerAddrs{VSR: a, Conf: g.any()})
	}
	for c := uint64(0); c < m; c++ {
		d.Clients = append(d.Clients, ClientAddrs{Serve: g.any(), Conf: g.any(), VSR: g.any()})
	}
	return d
}

// clone is a copy of d whose slices f may change.
func clone(d Deployment) Deployment {
	return Deployment{Servers: append([]ServerAddrs(nil), d.Servers...),
		Clients: append([]ClientAddrs(nil), d.Clients...)}
}

// TestWellFormed: WellFormed accepts random deployments of every size within the bounds (1 to
// MaxServers servers, 1 to MaxClients clients) and ExampleDeployment, and refuses each kind of
// malformed one (a size out of the bounds, a repeated address, an invalid one, servers out of
// go-vsr's order or not ordered by it).
func TestWellFormed(t *testing.T) {
	if !WellFormed(ExampleDeployment()) {
		t.Fatalf("ExampleDeployment is not well formed")
	}
	for k := 0; k < 300; k++ {
		n, m := 1+rnd(MaxServers), 1+rnd(MaxClients)
		if k%3 == 0 {
			n, m = 1+rnd(8), 1+rnd(8)
		}
		if d := randomDeployment(n, m, false); !WellFormed(d) {
			t.Fatalf("a random deployment (%d servers, %d clients) is not well formed: %v", n, m, d)
		}
	}
	for _, nm := range [][2]uint64{{1, 1}, {MaxServers, 1}, {1, MaxClients}, {MaxServers, MaxClients}} {
		if d := randomDeployment(nm[0], nm[1], false); !WellFormed(d) {
			t.Errorf("%d servers, %d clients refused", nm[0], nm[1])
		}
	}
	for _, nm := range [][2]uint64{{0, 1}, {1, 0}, {1, MaxClients + 1}} {
		if d := randomDeployment(nm[0], nm[1], false); WellFormed(d) {
			t.Errorf("%d servers, %d clients passed", nm[0], nm[1])
		}
	}
	// MaxServers + 1 servers in order, on one IP
	big := randomDeployment(1, 1, false)
	big.Servers = nil
	for i := uint64(0); i <= MaxServers; i++ {
		big.Servers = append(big.Servers, ServerAddrs{VSR: fmt.Sprintf("127.0.0.1:%d", 2000+i),
			Conf: fmt.Sprintf("127.0.0.2:%d", 2000+i)})
	}
	if WellFormed(big) {
		t.Errorf("%d servers passed", MaxServers+1)
	}
	d := randomDeployment(3, 2, false)
	d.Servers[0].VSR, d.Servers[1].VSR, d.Servers[2].VSR = "127.0.0.1:7001", "127.0.0.1:7002", "127.0.0.1:7003"
	if !WellFormed(d) {
		t.Fatalf("the base deployment is not well formed: %v", d)
	}
	bad := func(f func(*Deployment)) Deployment {
		b := clone(d)
		f(&b)
		return b
	}
	for name, b := range map[string]Deployment{
		"a server's two addresses the same": bad(func(b *Deployment) { b.Servers[1].Conf = b.Servers[1].VSR }),
		"two servers' addresses the same":   bad(func(b *Deployment) { b.Servers[2].Conf = b.Servers[0].Conf }),
		"a client's address a server's":     bad(func(b *Deployment) { b.Clients[1].VSR = b.Servers[2].VSR }),
		"a client's two addresses the same": bad(func(b *Deployment) { b.Clients[0].Conf = b.Clients[0].Serve }),
		"two clients' addresses the same":   bad(func(b *Deployment) { b.Clients[1].Serve = b.Clients[0].Serve }),
		"an ephemeral port":                 bad(func(b *Deployment) { b.Servers[0].Conf = "127.0.0.9:40000" }),
		"no port":                           bad(func(b *Deployment) { b.Clients[0].Serve = "127.0.0.9" }),
		"a host name":                       bad(func(b *Deployment) { b.Clients[1].Conf = "localhost:7701" }),
		"a leading zero":                    bad(func(b *Deployment) { b.Clients[0].VSR = "127.0.09.1:7700" }),
		"port zero":                         bad(func(b *Deployment) { b.Servers[1].Conf = "127.0.0.9:0" }),
		"servers out of order":              bad(func(b *Deployment) { b.Servers[0], b.Servers[1] = b.Servers[1], b.Servers[0] }),
		"servers on IPs go-vsr does not order": bad(func(b *Deployment) {
			b.Servers[0].VSR, b.Servers[1].VSR, b.Servers[2].VSR = "10.77.1.1:7000", "10.77.2.1:7000", "10.77.3.1:7000"
		}),
	} {
		if WellFormed(b) {
			t.Errorf("%s: passed (%v)", name, b)
		}
	}
}

// TestBadDeployment: on a malformed deployment, or an index that is no machine's, every program
// returns at once (the theorem's malformed deployments: each machine stops after its check).
func TestBadDeployment(t *testing.T) {
	good := randomDeployment(3, 2, false)
	malformed := clone(good)
	malformed.Clients[0].Serve = good.Servers[0].VSR
	done := make(chan string, 8)
	run := func(name string, f func()) {
		go func() { f(); done <- name }()
	}
	run("Orch(malformed)", func() { Orch(malformed) })
	run("Server(malformed, 0)", func() { Server(malformed, 0) })
	run("Client(malformed, 0)", func() { Client(malformed, 0) })
	run("Server(good, 3)", func() { Server(good, 3) })
	run("Client(good, 2)", func() { Client(good, 2) })
	for k := 0; k < 5; k++ {
		select {
		case <-done:
		case <-time.After(5 * time.Second):
			t.Fatalf("a program did not return on a malformed deployment")
		}
	}
}

// The variables a child of TestDeployment reads.
const (
	childVar = "VSRNET_CHILD" // "1": this process is a run's child
	runsVar  = "VSRNET_RUNS"  // how many runs TestDeployment makes (default 8)
	parVar   = "VSRNET_PAR"   // how many runs at once (default 4)
	nsVar    = "VSRNET_NS"    // a child's number of servers (TestDeployment: run i has 1 + i % runMaxServers)
)

// runMaxServers and runMaxClients bound a run's deployment (all its machines in one process).
const (
	runMaxServers = 7
	runMaxClients = 6
)

func envInt(name string, def int) int {
	if v, err := strconv.Atoi(os.Getenv(name)); err == nil && v > 0 {
		return v
	}
	return def
}

// TestDeployment (the non-vacuity test) makes VSRNET_RUNS runs, each of a random well-formed
// deployment and a random configuration, each in a child process of its own (the servers never
// stop, and hold their ports), run i with 1 + i % runMaxServers servers: porcupine must accept every history, and over the runs puts and
// gets must be answered, some get must find a value, and deployments of 1 server and of more
// than 2 must run.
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
			cmd.Env = append(os.Environ(), childVar+"=1", fmt.Sprintf("%s=%d", nsVar, 1+i%runMaxServers))
			out, err := cmd.CombinedOutput()
			mu.Lock()
			defer mu.Unlock()
			if err != nil {
				t.Errorf("run %d: %v\n%s", i, err, out)
				return
			}
			for _, l := range strings.Split(string(out), "\n") {
				if k := strings.Index(l, "vsrnet-count "); k >= 0 {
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
	for _, k := range []string{"put", "get", "get-found"} {
		if totals[k] == 0 {
			t.Errorf("no %s answered over %d runs", k, runs)
		}
	}
	if runs >= 8 && (totals["N=1"] == 0 || totals["N>2"] == 0) {
		t.Errorf("over %d runs, no deployment of 1 server or none of more than 2: %v", runs, totals)
	}
}

// TestDeploymentRun is one run of a random deployment (1 to runMaxServers servers, 1 to
// runMaxClients clients, at addresses free now), in this process (a child of TestDeployment):
// its servers and client machines (Server(d, i) and Client(d, c), as the theorem's machines run
// them), then the orchestrator's steps (Orch's, with remote.Run in place of remote.Check, at
// Ops operations per client, with the answered operations counted).
func TestDeploymentRun(t *testing.T) {
	if os.Getenv(childVar) == "" {
		t.Skip("run by TestDeployment, in a process of its own")
	}
	d := randomDeployment(uint64(envInt(nsVar, 1+int(rnd(runMaxServers)))), 1+rnd(runMaxClients), true)
	if !WellFormed(d) {
		t.Fatalf("a random deployment is not well formed: %v", d)
	}
	ns := uint64(len(d.Servers))
	for i := uint64(0); i < ns; i++ {
		go Server(d, i)
	}
	for c := uint64(0); c < uint64(len(d.Clients)); c++ {
		go Client(d, c)
	}
	time.Sleep(200 * time.Millisecond)
	conf := choose(ns)
	Configure(d, conf)
	counts := map[string]*atomic.Int64{"put": {}, "get": {}, "get-found": {}}
	cdc := Codec()
	dec := cdc.DecOut
	cdc.DecOut = func(b []byte) (any, bool) {
		o, ok := dec(b)
		if ok && !o.(Out).Unknown {
			x := o.(Out)
			switch {
			case x.Done:
				counts["put"].Add(1)
			case x.Found:
				counts["get"].Add(1)
				counts["get-found"].Add(1)
			default:
				counts["get"].Add(1)
			}
		}
		return o, ok
	}
	if r := remote.Run(Model(), serveAddrs(d), cdc, Gen, int(Ops), attempt(), 0); r != porcupine.Ok {
		t.Fatalf("porcupine: %v (configuration %v, deployment %v)", r, conf, d)
	}
	nk := "N>2"
	if ns == 1 {
		nk = "N=1"
	} else if ns == 2 {
		nk = "N=2"
	}
	fmt.Printf("vsrnet-count %s 1\n", nk)
	fmt.Printf("vsrnet-count servers=%d 1\n", ns)
	fmt.Printf("vsrnet-count clients=%d 1\n", len(d.Clients))
	for k, v := range counts {
		fmt.Printf("vsrnet-count %s %d\n", k, v.Load())
	}
}

// TestControlPhantom (the negative control): client machines whose gets return a value nobody
// put, as a store that invents values would, are caught.
func TestControlPhantom(t *testing.T) {
	var addrs []string
	for c := 0; c < 6; c++ {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		addrs = append(addrs, l.Addr().String())
		l.Close()
	}
	phantom := func(sys any, in any) any {
		if in.(In).Put {
			return Out{Done: true}
		}
		return Out{Found: true, V: "phantom"}
	}
	for c := range addrs {
		go remote.ServeClient(c, addrs[c], func(int) any { return nil }, phantom, Codec(), attempt())
	}
	time.Sleep(200 * time.Millisecond)
	if r := remote.Run(Model(), addrs, Codec(), Gen, int(Ops), attempt(), 0); r != porcupine.Illegal {
		t.Fatalf("porcupine: %v, want Illegal", r)
	}
}

// TestModel checks the model's verdicts on small histories.
func TestModel(t *testing.T) {
	m := Model()
	op := func(c int, in In, o Out, t0, t1 int64) porcupine.Operation {
		return porcupine.Operation{ClientId: c, Input: in, Output: o, Call: t0, Return: t1}
	}
	put := func(k, v string) In { return In{Put: true, K: k, V: v} }
	get := func(k string) In { return In{K: k} }
	got := func(v string) Out { return Out{Found: true, V: v} }
	unk := Out{Unknown: true}
	done := Out{Done: true}
	cases := []struct {
		name string
		h    []porcupine.Operation
		ok   bool
	}{
		{"empty get", []porcupine.Operation{op(0, get("a"), Out{}, 0, 1)}, true},
		{"phantom", []porcupine.Operation{op(0, get("a"), got("x"), 0, 1)}, false},
		{"put get", []porcupine.Operation{op(0, put("a", "x"), done, 0, 1),
			op(1, get("a"), got("x"), 2, 3)}, true},
		{"stale", []porcupine.Operation{op(0, put("a", "x"), done, 0, 1),
			op(0, put("a", "y"), done, 2, 3), op(1, get("a"), got("x"), 4, 5)}, false},
		{"lost", []porcupine.Operation{op(0, put("a", "x"), done, 0, 1),
			op(1, get("a"), Out{}, 2, 3)}, false},
		{"concurrent", []porcupine.Operation{op(0, put("a", "x"), done, 0, 3),
			op(1, get("a"), got("x"), 1, 2)}, true},
		{"pending late", []porcupine.Operation{op(0, put("a", "x"), unk, 0, 1),
			op(1, get("a"), Out{}, 2, 3), op(1, get("a"), got("x"), 4, 5)}, true},
		{"pending once", []porcupine.Operation{op(0, put("a", "x"), unk, 0, 1),
			op(1, get("a"), got("x"), 2, 3), op(1, put("a", "y"), done, 4, 5),
			op(1, get("a"), got("x"), 6, 7)}, false},
		{"pending revives", []porcupine.Operation{op(0, put("a", "x"), unk, 0, 1),
			op(1, put("a", "y"), done, 2, 3), op(1, get("a"), got("x"), 4, 5)}, true},
		{"put answered as get", []porcupine.Operation{op(0, put("a", "x"), Out{}, 0, 1)}, false},
		{"get answered as put", []porcupine.Operation{op(0, get("a"), done, 0, 1)}, false},
		{"unknown get", []porcupine.Operation{op(0, get("a"), unk, 0, 1)}, true},
		{"keys", []porcupine.Operation{op(0, put("a", "x"), done, 0, 1),
			op(1, get("b"), got("x"), 2, 3)}, false},
	}
	for _, tc := range cases {
		if r := porcupine.CheckOperations(m, tc.h); r != tc.ok {
			t.Errorf("%s: got %v, want %v", tc.name, r, tc.ok)
		}
	}
}

// TestCodec checks that inputs and outputs decode to themselves.
func TestCodec(t *testing.T) {
	cd := Codec()
	for _, in := range []In{{Put: true, K: "k0", V: "v123"}, {K: "k1"}, {Put: true, K: "", V: ""}} {
		x, ok := cd.DecIn(cd.EncIn(in))
		if !ok || x.(In) != in {
			t.Errorf("input %v: %v %v", in, x, ok)
		}
	}
	for _, o := range []Out{{}, {Unknown: true}, {Done: true}, {Found: true, V: "v0"}} {
		x, ok := cd.DecOut(cd.EncOut(o))
		if !ok || x.(Out) != o {
			t.Errorf("output %v: %v %v", o, x, ok)
		}
	}
	for c := 0; c < int(MaxClients); c++ {
		for j := 0; j < 50; j++ {
			in := Gen(c).(In)
			if in.Put && (in.V == "" || len(in.K) != 2 || strings.Contains(in.V, " ") ||
				!strings.HasPrefix(in.V, "v"+digits(uint64(c))+"-")) {
				t.Errorf("Gen(%d) = %v", c, in)
			}
		}
	}
}

package craqnet

import (
	"bytes"
	"encoding/json"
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
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
)

// A test deployment's machines listen on loopback addresses (127.0.0.0/8 is all loopback on
// Linux, so no network namespace is needed): every address at 127.<a>.<b>.<c> for random a, b,
// c, at a random port 1024-32767 (below Linux's ephemeral range, which AddrOk refuses).

// addrGen hands out distinct addresses; with free set, only ones that can be listened on now.
type addrGen struct {
	seen map[string]bool
	free bool
}

func newAddrGen(free bool) *addrGen {
	return &addrGen{seen: map[string]bool{}, free: free}
}

// listenable says whether a can be listened on now.
func listenable(a string) bool {
	l, err := net.Listen("tcp", a)
	if err != nil {
		return false
	}
	l.Close()
	return true
}

// next is a new address on a random loopback host.
func (g *addrGen) next() string {
	for {
		a := fmt.Sprintf("127.%d.%d.%d:%d", 1+rnd(254), rnd(256), 1+rnd(254), 1024+rnd(32768-1024))
		if g.seen[a] || (g.free && !listenable(a)) {
			continue
		}
		g.seen[a] = true
		return a
	}
}

// randomDeployment is a deployment of n chain nodes and m clients at random addresses (see above);
// with free, addresses that can be listened on now.
func randomDeployment(n uint64, m uint64, free bool) Deployment {
	g := newAddrGen(free)
	d := Deployment{Coordinator: g.next()}
	for i := uint64(0); i < n; i++ {
		d.Nodes = append(d.Nodes, NodeAddrs{RPC: g.next(), Conf: g.next()})
	}
	for c := uint64(0); c < m; c++ {
		d.Clients = append(d.Clients, ClientAddrs{Serve: g.next(), Conf: g.next()})
	}
	return d
}

// clone is a copy of d whose slices f may change.
func clone(d Deployment) Deployment {
	return Deployment{Coordinator: d.Coordinator, Nodes: append([]NodeAddrs(nil), d.Nodes...),
		Clients: append([]ClientAddrs(nil), d.Clients...)}
}

// TestWellFormed: WellFormed accepts random deployments of every size within the bounds (1 to
// MaxNodes chain nodes, 1 to MaxClients clients; up to 2000 clients tried) and ExampleDeployment,
// and refuses each kind of malformed one (a size out of the bounds, a repeated address, an invalid
// one). More than MaxClients clients (2^30 + 1 addresses, 32 GiB) is not tried: WellFormed checks
// the size first, as it checks MaxNodes + 1 nodes.
func TestWellFormed(t *testing.T) {
	if !WellFormed(ExampleDeployment()) {
		t.Fatalf("ExampleDeployment is not well formed")
	}
	for k := 0; k < 300; k++ {
		n, m := 1+rnd(MaxNodes), 1+rnd(300)
		if k%3 == 0 {
			n, m = 1+rnd(3), 1+rnd(3)
		}
		if d := randomDeployment(n, m, false); !WellFormed(d) {
			t.Fatalf("a random deployment (%d nodes, %d clients) is not well formed: %v", n, m, d)
		}
	}
	for _, nm := range [][2]uint64{{1, 1}, {MaxNodes, 1}, {1, 2000}, {MaxNodes, 2000}} {
		if d := randomDeployment(nm[0], nm[1], false); !WellFormed(d) {
			t.Errorf("%d nodes, %d clients refused", nm[0], nm[1])
		}
	}
	for _, nm := range [][2]uint64{{0, 1}, {1, 0}, {0, 0}, {MaxNodes + 1, 1}} {
		if d := randomDeployment(nm[0], nm[1], false); WellFormed(d) {
			t.Errorf("%d nodes, %d clients passed", nm[0], nm[1])
		}
	}
	if WellFormed(Deployment{}) {
		t.Errorf("the empty deployment passed")
	}
	d := randomDeployment(3, 2, false)
	bad := func(f func(*Deployment)) Deployment {
		b := clone(d)
		f(&b)
		return b
	}
	for name, b := range map[string]Deployment{
		"a node's address the coordinator's":   bad(func(b *Deployment) { b.Nodes[1].RPC = b.Coordinator }),
		"a node's two addresses the same":      bad(func(b *Deployment) { b.Nodes[0].Conf = b.Nodes[0].RPC }),
		"two nodes' addresses the same":        bad(func(b *Deployment) { b.Nodes[2].RPC = b.Nodes[0].RPC }),
		"two nodes' conf addresses the same":   bad(func(b *Deployment) { b.Nodes[2].Conf = b.Nodes[1].Conf }),
		"a client's address a node's":          bad(func(b *Deployment) { b.Clients[1].Serve = b.Nodes[2].RPC }),
		"a client's address the coordinator's": bad(func(b *Deployment) { b.Clients[0].Conf = b.Coordinator }),
		"a client's two addresses the same":    bad(func(b *Deployment) { b.Clients[0].Conf = b.Clients[0].Serve }),
		"two clients' addresses the same":      bad(func(b *Deployment) { b.Clients[1].Serve = b.Clients[0].Serve }),
		"an ephemeral port":                    bad(func(b *Deployment) { b.Nodes[0].Conf = "127.0.0.9:40000" }),
		"no port":                              bad(func(b *Deployment) { b.Clients[0].Serve = "127.0.0.9" }),
		"a host name":                          bad(func(b *Deployment) { b.Clients[1].Conf = "localhost:7701" }),
		"a leading zero":                       bad(func(b *Deployment) { b.Nodes[1].RPC = "127.0.09.1:7700" }),
		"port zero":                            bad(func(b *Deployment) { b.Nodes[1].Conf = "127.0.0.9:0" }),
		"port too big":                         bad(func(b *Deployment) { b.Nodes[1].Conf = "127.0.0.9:65536" }),
		"a wildcard coordinator":               bad(func(b *Deployment) { b.Coordinator = ":7001" }),
		"an empty address":                     bad(func(b *Deployment) { b.Coordinator = "" }),
		"an octet above 255":                   bad(func(b *Deployment) { b.Nodes[0].RPC = "127.0.256.1:7001" }),
		"a class E address":                    bad(func(b *Deployment) { b.Nodes[0].RPC = "240.0.0.1:7001" }),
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
	malformed.Clients[0].Serve = good.Nodes[0].RPC
	done := make(chan string, 16)
	run := func(name string, f func()) {
		go func() { f(); done <- name }()
	}
	run("Orch(malformed)", func() { Orch(malformed) })
	run("Coordinator(malformed)", func() { Coordinator(malformed) })
	run("Node(malformed, 0)", func() { Node(malformed, 0) })
	run("Client(malformed, 0)", func() { Client(malformed, 0) })
	run("Orch(empty)", func() { Orch(Deployment{}) })
	run("Coordinator(empty)", func() { Coordinator(Deployment{}) })
	run("Node(good, 3)", func() { Node(good, 3) })
	run("Client(good, 2)", func() { Client(good, 2) })
	for k := 0; k < 8; k++ {
		select {
		case <-done:
		case <-time.After(5 * time.Second):
			t.Fatalf("a program did not return on a malformed deployment")
		}
	}
}

// The variables TestDeployment's children read.
const (
	roleVar   = "CRAQNET_ROLE"   // "run": a run's child; "coordinator", "node <i>": a server's
	deployVar = "CRAQNET_DEPLOY" // a server's deployment (JSON)
	runsVar   = "CRAQNET_RUNS"   // how many runs TestDeployment makes (default 8)
	parVar    = "CRAQNET_PAR"    // how many runs at once (default 4)
	nsVar     = "CRAQNET_NS"     // a run's number of chain nodes (TestDeployment: run i has 1 + i % runMaxNodes)
)

// runMaxNodes and runMaxClients bound a run's deployment.
const (
	runMaxNodes   = 7
	runMaxClients = 6
)

func envInt(name string, def int) int {
	if v, err := strconv.Atoi(os.Getenv(name)); err == nil && v > 0 {
		return v
	}
	return def
}

// TestMain runs a server's program when this binary is a server's child (one process per server
// machine: net/rpc's DefaultServer and net/http's DefaultServeMux are a process's, and each server
// machine registers "RPC" with them), the tests otherwise. Run them with the real net/rpc and
// net/http (go test) and with the models (a GOROOT of models/goroot.py farm, go test -tags
// netmodel).
func TestMain(m *testing.M) {
	role := os.Getenv(roleVar)
	if role == "coordinator" || strings.HasPrefix(role, "node ") {
		var d Deployment
		if err := json.Unmarshal([]byte(os.Getenv(deployVar)), &d); err != nil {
			panic(err)
		}
		if role == "coordinator" {
			Coordinator(d)
		} else {
			i, err := strconv.ParseUint(strings.TrimPrefix(role, "node "), 10, 64)
			if err != nil {
				panic(err)
			}
			Node(d, i)
		}
		os.Exit(0)
	}
	os.Exit(m.Run())
}

// TestDeployment (the non-vacuity test) makes CRAQNET_RUNS runs, each of a random well-formed
// deployment, a random configuration and random removals, each in a child process of its own
// (TestDeploymentRun), run i with 1 + i % runMaxNodes chain nodes: porcupine must accept every
// history, every run must answer some operation (no machine stuck at its start), and over the
// runs some get must find a value, removals must be asked for,
// and chains of 1 node, of 2 and of more than 2, late joins, and both read modes must run.
func TestDeployment(t *testing.T) {
	if testing.Short() {
		t.Skip("each run takes several seconds (the start-up wait StartMs, the late joins)")
	}
	if os.Getenv(roleVar) != "" {
		t.Skip("a child runs TestDeploymentRun only")
	}
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	runs, par := envInt(runsVar, 8), envInt(parVar, 4)
	totals := map[string]int{}
	shapes := map[string]bool{}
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
			cmd.Env = append(os.Environ(), roleVar+"=run", fmt.Sprintf("%s=%d", nsVar, 1+i%runMaxNodes))
			out, err := cmd.CombinedOutput()
			mu.Lock()
			defer mu.Unlock()
			if err != nil {
				t.Errorf("run %d: %v\n%s", i, err, out)
				return
			}
			for _, l := range strings.Split(string(out), "\n") {
				if k := strings.Index(l, "craqnet-count "); k >= 0 {
					f := strings.Fields(l[k:])
					if len(f) == 3 {
						n, _ := strconv.Atoi(f[2])
						totals[f[1]] += n
					}
				}
				if k := strings.Index(l, "craqnet-shape "); k >= 0 {
					shapes[strings.TrimSpace(l[k+len("craqnet-shape "):])] = true
				}
				if strings.Contains(l, "craqnet: removing node") {
					totals["removals"]++
				}
			}
		}(i)
	}
	wg.Wait()
	t.Logf("over %d runs: %v; %d (nodes, clients) shapes", runs, totals, len(shapes))
	for _, k := range []string{"answered", "get-found", "removals"} {
		if totals[k] == 0 {
			t.Errorf("no %s over %d runs", k, runs)
		}
	}
	if runs >= runMaxNodes {
		for _, k := range []string{"N=1", "N=2", "N>2", "late>0", "readtail", "apportioned"} {
			if totals[k] == 0 {
				t.Errorf("over %d runs, none with %s: %v", runs, k, totals)
			}
		}
	}
}

// TestDeploymentRun is one run of a random deployment (CRAQNET_NS chain nodes, 1 to
// runMaxClients clients, at addresses free now), in this process (a child of TestDeployment): the
// coordinator and the chain nodes each a child process of this one (Coordinator(d), Node(d, i), as
// the theorem's machines run them), the client machines here (Client(d, c)), then the
// orchestrator's steps (Orch's, with remote.Run in place of remote.Check, at K operations per
// client, with the answered operations counted).
func TestDeploymentRun(t *testing.T) {
	if os.Getenv(roleVar) != "run" {
		t.Skip("run by TestDeployment, in a process of its own")
	}
	d := randomDeployment(uint64(envInt(nsVar, 1+int(rnd(runMaxNodes)))), 1+rnd(runMaxClients), true)
	if !WellFormed(d) {
		t.Fatalf("a random deployment is not well formed: %v", d)
	}
	js, err := json.Marshal(d)
	if err != nil {
		t.Fatal(err)
	}
	roles := []string{"coordinator"}
	for i := range d.Nodes {
		roles = append(roles, fmt.Sprintf("node %d", i))
	}
	exited := make(chan string, len(roles))
	for _, role := range roles {
		cmd := exec.Command(os.Args[0], "-test.run=^$")
		cmd.Env = append(os.Environ(), roleVar+"="+role, deployVar+"="+string(js))
		var out bytes.Buffer
		cmd.Stdout = &out
		cmd.Stderr = &out
		if err := cmd.Start(); err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { cmd.Process.Kill() })
		go func(role string) {
			err := cmd.Wait()
			exited <- fmt.Sprintf("%s ended (%v):\n%s", role, err, out.String())
		}(role)
	}
	for c := uint64(0); c < uint64(len(d.Clients)); c++ {
		go Client(d, c)
	}
	time.Sleep(200 * time.Millisecond)
	ns := uint64(len(d.Nodes))
	conf := choose(ns)
	configure(d, conf, plan(conf, uint64(len(d.Clients))))
	time.Sleep(time.Duration(StartMs) * time.Millisecond)
	// the answered operations, and the gets among them that found a value (a put's answer and a
	// get's of a key with no value are both Out{}: the outputs do not tell them apart)
	counts := map[string]*atomic.Int64{"answered": {}, "get-found": {}}
	cdc := Codec()
	dec := cdc.DecOut
	cdc.DecOut = func(b []byte) (any, bool) {
		o, ok := dec(b)
		if ok && !o.(Out).Unknown {
			counts["answered"].Add(1)
			if o.(Out).Found {
				counts["get-found"].Add(1)
			}
		}
		return o, ok
	}
	if r := remote.Run(Model(), serveAddrs(d), cdc, gens(uint64(len(d.Clients))), int(K), attempt(), 0); r != porcupine.Ok {
		t.Fatalf("porcupine: %v (configuration %v, deployment %v)", r, conf, d)
	}
	select {
	case e := <-exited:
		t.Fatal(e)
	default:
	}
	if counts["answered"].Load() == 0 {
		t.Fatalf("no operation answered (configuration %v, deployment %v)", conf, d)
	}
	nk := "N>2"
	if ns == 1 {
		nk = "N=1"
	} else if ns == 2 {
		nk = "N=2"
	}
	fmt.Printf("craqnet-count %s 1\n", nk)
	if conf.Late > 0 {
		fmt.Printf("craqnet-count late>0 1\n")
	}
	if conf.ReadTail == 1 {
		fmt.Printf("craqnet-count readtail 1\n")
	} else {
		fmt.Printf("craqnet-count apportioned 1\n")
	}
	fmt.Printf("craqnet-shape %d %d\n", ns, len(d.Clients))
	for k, v := range counts {
		fmt.Printf("craqnet-count %s %d\n", k, v.Load())
	}
}

// TestControlPhantom (the negative control): client machines whose gets return a value nobody
// put, as a store that invents values would, are caught.
func TestControlPhantom(t *testing.T) {
	var addrs []string
	for c := 0; c < 5; c++ {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		addrs = append(addrs, l.Addr().String())
		l.Close()
	}
	phantom := func(sys any, in any) any {
		if in.(In).Put {
			return Out{}
		}
		return Out{Found: true, V: "phantom"}
	}
	for c := range addrs {
		go remote.ServeClient(c, addrs[c], func(int) any { return nil }, phantom, Codec(), attempt())
	}
	time.Sleep(200 * time.Millisecond)
	if r := remote.Run(Model(), addrs, Codec(), gens(uint64(len(addrs))), int(K), attempt(), 0); r != porcupine.Illegal {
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
	cases := []struct {
		name string
		h    []porcupine.Operation
		ok   bool
	}{
		{"empty get", []porcupine.Operation{op(0, get("a"), Out{}, 0, 1)}, true},
		{"phantom", []porcupine.Operation{op(0, get("a"), got("x"), 0, 1)}, false},
		{"put get", []porcupine.Operation{op(0, put("a", "x"), Out{}, 0, 1), op(1, get("a"), got("x"), 2, 3)}, true},
		{"stale", []porcupine.Operation{op(0, put("a", "x"), Out{}, 0, 1), op(1, get("a"), Out{}, 2, 3)}, false},
		{"concurrent", []porcupine.Operation{op(0, put("a", "x"), Out{}, 0, 3), op(1, get("a"), Out{}, 1, 2)}, true},
		{"other key", []porcupine.Operation{op(0, put("a", "x"), Out{}, 0, 1), op(1, get("b"), Out{}, 2, 3)}, true},
		{"pending seen", []porcupine.Operation{op(0, put("a", "x"), unk, 0, 1), op(1, get("a"), got("x"), 2, 3)}, true},
		{"pending unseen", []porcupine.Operation{op(0, put("a", "x"), unk, 0, 1), op(1, get("a"), Out{}, 2, 3)}, true},
		{"pending late", []porcupine.Operation{op(0, put("a", "x"), unk, 0, 1), op(1, put("a", "y"), Out{}, 2, 3),
			op(1, get("a"), got("x"), 4, 5)}, true},
		{"pending once", []porcupine.Operation{op(0, put("a", "x"), unk, 0, 1), op(1, get("a"), got("x"), 2, 3),
			op(1, put("a", "y"), Out{}, 4, 5), op(1, get("a"), got("x"), 6, 7)}, false},
		{"unknown get", []porcupine.Operation{op(0, get("a"), unk, 0, 1)}, true},
		{"before call", []porcupine.Operation{op(1, get("a"), got("x"), 0, 1), op(0, put("a", "x"), unk, 2, 3)}, false},
	}
	for _, tc := range cases {
		if r := porcupine.CheckOperations(m, tc.h); r != tc.ok {
			t.Errorf("%s: got %v, want %v", tc.name, r, tc.ok)
		}
	}
}

// TestConfCodec checks that decode inverts encode on the configurations and removals the
// orchestrator chooses, for every number of chain nodes, and that a machine of a deployment of
// another size refuses them.
func TestConfCodec(t *testing.T) {
	for n := uint64(1); n <= MaxNodes; n++ {
		for i := 0; i < 50; i++ {
			conf := choose(n)
			if conf.N != n || conf.Late > MaxLate || conf.Late >= n || conf.ReadTail > 1 {
				t.Fatalf("choose(%d) = %v", n, conf)
			}
			nc := 1 + rnd(8)
			rs := plan(conf, nc)
			for c := uint64(0); c < nc; c++ {
				m := mine(rs, c)
				if uint64(len(m)) > MaxRemovals {
					t.Fatalf("too many removals")
				}
				d, drs, ok := decode(conf.encode(m), n)
				if !ok || d != conf || len(drs) != len(m) {
					t.Fatalf("decode(encode(%v, %v)) = %v, %v, %v", conf, m, d, drs, ok)
				}
				for j := range m {
					if drs[j].Node != m[j].Node || drs[j].After != m[j].After {
						t.Fatalf("removal %d: %v, want %v", j, drs[j], m[j])
					}
				}
				if _, _, ok := decode(conf.encode(m), n+1); ok {
					t.Fatalf("a machine of %d nodes accepted %v", n+1, conf)
				}
			}
		}
	}
}

// TestGens: gens's puts put distinct values "v<c>-<j>", client c's j-th input's.
func TestGens(t *testing.T) {
	g := gens(3)
	seen := map[string]bool{}
	for j := 0; j < 50; j++ {
		for c := 0; c < 3; c++ {
			in := g(c).(In)
			if !in.Put {
				continue
			}
			if want := "v" + digits(uint64(c)) + "-" + digits(uint64(j)); in.V != want {
				t.Fatalf("client %d's input %d puts %q, want %q", c, j, in.V, want)
			}
			if seen[in.V] {
				t.Fatalf("value %q put twice", in.V)
			}
			seen[in.V] = true
		}
	}
}

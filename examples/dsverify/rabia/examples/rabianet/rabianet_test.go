package rabianet

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"math/rand"
	"net"
	"os"
	"os/exec"
	"strconv"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/anishathalye/porcupine"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
	"rabia/internal/config"
)

// The variables a machine process of TestDeployment reads: Rabia's configuration is a process
// global (config.Conf), so every server and client machine of a run is this test binary
// re-executed, one process per machine, as the theorem's machines are.
const (
	deployVar = "RABIANET_DEPLOYMENT" // the deployment, as JSON
	roleVar   = "RABIANET_ROLE"       // "s<i>": Server(d, i); "c<c>": Client(d, c)
	runsVar   = "RABIANET_RUNS"       // how many runs TestDeployment makes (default 8)
	parVar    = "RABIANET_PAR"        // how many runs at once (default 2)
)

// TestMain runs a machine of a TestDeployment run when the environment names one.
func TestMain(m *testing.M) {
	if role := os.Getenv(roleVar); role != "" {
		var d Deployment
		if err := json.Unmarshal([]byte(os.Getenv(deployVar)), &d); err != nil {
			panic(err)
		}
		k, err := strconv.ParseUint(role[1:], 10, 64)
		if err != nil {
			panic(err)
		}
		if role[0] == 's' {
			Server(d, k)
		} else {
			Client(d, k)
		}
		os.Exit(0)
	}
	os.Exit(m.Run())
}

// rnd is a number below n, at random.
func rnd(n uint64) uint64 {
	return rand.Uint64() % n
}

// A test deployment's machines listen on loopback addresses (127.0.0.0/8 is all loopback on
// Linux, so no network namespace is needed): every address at 127.<a>.<b>.<c> for random a, b, c,
// every port 1024-32767 (outside Linux's ephemeral range, which AddrOk refuses).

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

// randomDeployment is a deployment of n servers and m clients at random addresses (see above);
// with free, addresses that can be listened on now.
func randomDeployment(n uint64, m uint64, free bool) Deployment {
	g := newAddrGen(free)
	var d Deployment
	for i := uint64(0); i < n; i++ {
		d.Servers = append(d.Servers, ServerAddrs{Proxy: g.any(), Net: g.any(), Conf: g.any()})
	}
	for c := uint64(0); c < m; c++ {
		d.Clients = append(d.Clients, ClientAddrs{Serve: g.any(), Conf: g.any()})
	}
	return d
}

// clone is a copy of d whose slices f may change.
func clone(d Deployment) Deployment {
	return Deployment{Servers: append([]ServerAddrs(nil), d.Servers...),
		Clients: append([]ClientAddrs(nil), d.Clients...)}
}

// TestWellFormed: WellFormed accepts random deployments of every number of servers within the
// bound (1 to MaxServers) and of 1 to 300 clients, and ExampleDeployment, and refuses each kind of
// malformed one (a size out of the bounds, a repeated address, an invalid one). (MaxClients, 2^32,
// is beyond what a test can build: its bound is checked by reading.)
func TestWellFormed(t *testing.T) {
	if !WellFormed(ExampleDeployment()) {
		t.Fatalf("ExampleDeployment is not well formed")
	}
	for k := 0; k < 300; k++ {
		n, m := 1+rnd(MaxServers), 1+rnd(300)
		if k%3 == 0 {
			n, m = 1+rnd(8), 1+rnd(8)
		}
		if d := randomDeployment(n, m, false); !WellFormed(d) {
			t.Fatalf("a random deployment (%d servers, %d clients) is not well formed: %v", n, m, d)
		}
	}
	for _, nm := range [][2]uint64{{1, 1}, {MaxServers, 1}, {1, 1000}, {MaxServers, 1000}} {
		if d := randomDeployment(nm[0], nm[1], false); !WellFormed(d) {
			t.Errorf("%d servers, %d clients refused", nm[0], nm[1])
		}
	}
	for _, nm := range [][2]uint64{{0, 1}, {1, 0}, {0, 0}, {MaxServers + 1, 1}} {
		if d := randomDeployment(nm[0], nm[1], false); WellFormed(d) {
			t.Errorf("%d servers, %d clients passed", nm[0], nm[1])
		}
	}
	d := randomDeployment(3, 2, false)
	if !WellFormed(d) {
		t.Fatalf("the base deployment is not well formed: %v", d)
	}
	bad := func(f func(*Deployment)) Deployment {
		b := clone(d)
		f(&b)
		return b
	}
	for name, b := range map[string]Deployment{
		"a server's two addresses the same":    bad(func(b *Deployment) { b.Servers[1].Conf = b.Servers[1].Proxy }),
		"a server's net and proxy the same":    bad(func(b *Deployment) { b.Servers[0].Net = b.Servers[0].Proxy }),
		"two servers' addresses the same":      bad(func(b *Deployment) { b.Servers[2].Net = b.Servers[0].Net }),
		"a client's address a server's":        bad(func(b *Deployment) { b.Clients[1].Serve = b.Servers[2].Proxy }),
		"a client's two addresses the same":    bad(func(b *Deployment) { b.Clients[0].Conf = b.Clients[0].Serve }),
		"two clients' addresses the same":      bad(func(b *Deployment) { b.Clients[1].Conf = b.Clients[0].Conf }),
		"an ephemeral port":                    bad(func(b *Deployment) { b.Servers[0].Conf = "127.0.0.9:40000" }),
		"no port":                              bad(func(b *Deployment) { b.Clients[0].Serve = "127.0.0.9" }),
		"a host name":                          bad(func(b *Deployment) { b.Clients[1].Conf = "localhost:7701" }),
		"a leading zero":                       bad(func(b *Deployment) { b.Servers[2].Proxy = "127.0.09.1:7700" }),
		"port zero":                            bad(func(b *Deployment) { b.Servers[1].Net = "127.0.0.9:0" }),
		"an empty address":                     bad(func(b *Deployment) { b.Clients[0].Conf = "" }),
		"an octet out of range":                bad(func(b *Deployment) { b.Servers[0].Proxy = "127.0.0.256:7700" }),
		"a first octet out of range (class E)": bad(func(b *Deployment) { b.Servers[0].Proxy = "240.0.0.1:7700" }),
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
	malformed.Clients[0].Serve = good.Servers[0].Proxy
	done := make(chan string, 8)
	run := func(name string, f func()) {
		go func() { f(); done <- name }()
	}
	run("Orch(malformed)", func() { Orch(malformed) })
	run("Server(malformed, 0)", func() { Server(malformed, 0) })
	run("Client(malformed, 0)", func() { Client(malformed, 0) })
	run("Server(good, 3)", func() { Server(good, 3) })
	run("Client(good, 2)", func() { Client(good, 2) })
	run("Orch(empty)", func() { Orch(Deployment{}) })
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

// runMaxServers and runMaxClients bound a run's deployment (one process per machine).
const (
	runMaxServers = 7
	runMaxClients = 6
)

// runDeployment is one run of the well-formed deployment d: its server and client machines, each
// a process running Server(d, i) or Client(d, c) as the theorem's machines do, then the
// orchestrator's steps (Orch's, in this process, with remote.Run in place of remote.Check, at
// StartMs and K operations per client, the largest wait and count Orch draws), with the answered
// operations counted in counts. It fails if porcupine does not accept the history, or a machine
// ends.
func runDeployment(d Deployment, conf Conf, counts map[string]int) error {
	js, err := json.Marshal(d)
	if err != nil {
		return err
	}
	type exit struct {
		role string
		err  error
		out  string
	}
	var roles []string
	for i := range d.Servers {
		roles = append(roles, fmt.Sprintf("s%d", i))
	}
	for c := range d.Clients {
		roles = append(roles, fmt.Sprintf("c%d", c))
	}
	exited := make(chan exit, len(roles))
	for _, role := range roles {
		cmd := exec.Command(os.Args[0], "-test.run=^$")
		cmd.Env = append(os.Environ(), deployVar+"="+string(js), roleVar+"="+role)
		var out bytes.Buffer
		cmd.Stdout = io.Discard
		cmd.Stderr = &out
		if err := cmd.Start(); err != nil {
			return err
		}
		defer cmd.Process.Kill()
		go func(role string) {
			err := cmd.Wait()
			exited <- exit{role, err, out.String()}
		}(role)
	}
	Configure(d, conf)
	time.Sleep(time.Duration(StartMs) * time.Millisecond)
	var put, get, found atomic.Int64
	cdc := Codec()
	dec := cdc.DecOut
	cdc.DecOut = func(b []byte) (any, bool) {
		o, ok := dec(b)
		if ok && !o.(Out).Unknown {
			switch x := o.(Out); {
			case x.Put:
				put.Add(1)
			case x.Found:
				get.Add(1)
				found.Add(1)
			default:
				get.Add(1)
			}
		}
		return o, ok
	}
	if r := remote.Run(Model(), serveAddrs(d), cdc, gens(uint64(len(d.Clients))), int(K), attempt(), 0); r != porcupine.Ok {
		return fmt.Errorf("porcupine: %v", r)
	}
	select {
	case e := <-exited:
		return fmt.Errorf("machine %s ended (%v):\n%s", e.role, e.err, e.out)
	default:
	}
	if put.Load()+get.Load() == 0 {
		return fmt.Errorf("no operation was answered")
	}
	counts["put"] += int(put.Load())
	counts["get"] += int(get.Load())
	counts["get-found"] += int(found.Load())
	return nil
}

// TestDeployment (the non-vacuity test) makes RABIANET_RUNS runs (RABIANET_PAR at once), each of
// a random well-formed deployment (run i with 1 + i % runMaxServers servers and 1 to
// runMaxClients clients, at loopback addresses free now) and a random configuration of it, each
// machine a process of its own: porcupine must accept every history, every run must answer some
// operation (no machine stuck at its start), over the runs puts and gets must be answered and
// some get must find a value, and deployments of 1 server, of 2, and of more, and configurations
// with F = 0 and F > 0, must run.
func TestDeployment(t *testing.T) {
	if testing.Short() {
		t.Skip("runs real deployments")
	}
	runs, par := envInt(runsVar, 8), envInt(parVar, 2)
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
			ns := uint64(1 + i%runMaxServers)
			d := randomDeployment(ns, 1+rnd(runMaxClients), true)
			if !WellFormed(d) {
				t.Errorf("run %d: a random deployment is not well formed: %v", i, d)
				return
			}
			conf := choose(ns)
			counts := map[string]int{}
			err := runDeployment(d, conf, counts)
			mu.Lock()
			defer mu.Unlock()
			if err != nil {
				t.Errorf("run %d (%d servers, %d clients, %v): %v", i, ns, len(d.Clients), conf, err)
				return
			}
			t.Logf("run %d: %d servers, %d clients, %v: %v", i, ns, len(d.Clients), conf, counts)
			for k, v := range counts {
				totals[k] += v
			}
			switch {
			case ns == 1:
				totals["N=1"]++
			case ns == 2:
				totals["N=2"]++
			default:
				totals["N>2"]++
			}
			if conf.F == 0 {
				totals["F=0"]++
			} else {
				totals["F>0"]++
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
	if runs >= 8 {
		for _, k := range []string{"N=1", "N=2", "N>2", "F=0", "F>0"} {
			if totals[k] == 0 {
				t.Errorf("over %d runs, no run with %s: %v", runs, k, totals)
			}
		}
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
			return Out{Put: true}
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
	call := func(c int, in In, o Out, t0, t1 int64) porcupine.Operation {
		return porcupine.Operation{ClientId: c, Input: in, Output: o, Call: t0, Return: t1}
	}
	put := func(k, v string) In { return In{Put: true, K: k, V: v} }
	get := func(k string) In { return In{K: k} }
	got := func(v string) Out { return Out{Found: v != "", V: v} }
	done := Out{Put: true}
	unk := Out{Unknown: true}
	cases := []struct {
		name string
		h    []porcupine.Operation
		ok   bool
	}{
		{"empty", []porcupine.Operation{call(0, get("a"), got(""), 0, 1)}, true},
		{"phantom", []porcupine.Operation{call(0, get("a"), got("x"), 0, 1)}, false},
		{"put get", []porcupine.Operation{call(0, put("a", "x"), done, 0, 1), call(1, get("a"), got("x"), 2, 3)}, true},
		{"stale", []porcupine.Operation{call(0, put("a", "x"), done, 0, 1), call(1, get("a"), got(""), 2, 3)}, false},
		{"other key", []porcupine.Operation{call(0, put("a", "x"), done, 0, 1), call(1, get("b"), got(""), 2, 3)}, true},
		{"pending", []porcupine.Operation{call(0, put("a", "x"), unk, 0, 1), call(1, get("a"), got("x"), 2, 3)}, true},
		{"pending not yet", []porcupine.Operation{call(0, put("a", "x"), unk, 0, 1), call(1, get("a"), got(""), 2, 3)}, true},
		{"pending once", []porcupine.Operation{call(0, put("a", "x"), unk, 0, 1), call(1, get("a"), got("x"), 2, 3),
			call(1, put("a", "y"), done, 4, 5), call(1, get("a"), got("x"), 6, 7)}, false},
		{"pending late", []porcupine.Operation{call(0, put("a", "x"), unk, 0, 1), call(1, put("a", "y"), done, 2, 3),
			call(1, get("a"), got("x"), 4, 5)}, true},
		{"unknown get", []porcupine.Operation{call(0, get("a"), unk, 0, 1)}, true},
	}
	for _, tc := range cases {
		if got := porcupine.CheckOperations(m, tc.h); got != tc.ok {
			t.Errorf("%s: got %v, want %v", tc.name, got, tc.ok)
		}
	}
}

// TestGen: Gen's keys are KeyLen bytes ("key00000", "key00001", Rabia's Conf.KeyLen), a round's
// put and get share a key, put values are distinct (over many clients, beyond ten) and non-empty,
// and each key gets a quarter of the rounds or more.
func TestGen(t *testing.T) {
	configure(nil, Conf{N: 3, F: 1}, 1)
	if uint64(config.Conf.KeyLen) != KeyLen {
		t.Fatalf("Conf.KeyLen = %d, KeyLen = %d", config.Conf.KeyLen, KeyLen)
	}
	const nc = 300
	seen := map[string]bool{}
	rounds := map[string]int{}
	for c := uint64(0); c < nc; c++ {
		for j := uint64(0); j < 2*K; j++ {
			in := Gen(c, j)
			if uint64(len(in.K)) != KeyLen || (in.K != "key00000" && in.K != "key00001") {
				t.Errorf("Gen(%d, %d) = %+v: key", c, j, in)
			}
			if in.Put != (j%2 == 0) || (in.Put && (seen[in.V] || in.V == "")) {
				t.Errorf("Gen(%d, %d) = %+v", c, j, in)
			}
			seen[in.V] = true
			if j%2 == 0 {
				rounds[in.K]++
			} else if in.K != Gen(c, j-1).K {
				t.Errorf("Gen(%d, %d) = %+v: not the put's key", c, j, in)
			}
		}
	}
	for _, k := range []string{"key00000", "key00001"} {
		if 4*uint64(rounds[k]) < nc*K {
			t.Errorf("Gen's rounds per key: %v", rounds)
		}
	}
	g := gens(3)
	for j := uint64(0); j < K; j++ {
		if g(1).(In) != Gen(1, j) {
			t.Errorf("gens: client 1's input %d", j)
		}
	}
	if g(3).(In) != Gen(3, 0) || g(-1).(In) != Gen(uint64(1<<64-1), 0) {
		t.Errorf("gens: a client outside the deployment")
	}
}

// TestCodec: inputs and outputs cross the remote wire.
func TestCodec(t *testing.T) {
	cdc := Codec()
	ins := []In{{}, {Put: true, K: "key00000", V: "v12-345"}, {K: "\xff\x00"}, {Put: true, K: "", V: "x"}}
	for _, in := range ins {
		if x, ok := cdc.DecIn(cdc.EncIn(in)); !ok || x.(In) != in {
			t.Errorf("%+v: decoded %v %v", in, x, ok)
		}
	}
	outs := []Out{{Unknown: true}, {Put: true}, {Found: true, V: "v"}, {}}
	for _, o := range outs {
		if x, ok := cdc.DecOut(cdc.EncOut(o)); !ok || x.(Out) != o {
			t.Errorf("%+v: decoded %v %v", o, x, ok)
		}
	}
	for _, b := range [][]byte{{}, {2}, {1, 9, 0, 0, 0, 0, 0, 0, 0}} {
		if _, ok := cdc.DecIn(b); ok {
			t.Errorf("DecIn(%v)", b)
		}
	}
}

// TestConfig: every configuration choose(ns) can pick crosses the wire, a machine of a deployment
// of another size refuses it, and configure sets Rabia's Conf from it.
func TestConfig(t *testing.T) {
	for _, ns := range []uint64{1, 2, 3, 4, 5, 7, 254, MaxServers} {
		seen := map[Conf]bool{}
		for i := 0; i < 20000; i++ {
			c := choose(ns)
			d, ok := decode(c.encode(), ns)
			if !ok || d != c || c.N != ns || 2*c.F >= ns {
				t.Fatalf("%v: decoded %v, %v", c, d, ok)
			}
			if _, ok := decode(c.encode(), ns+1); ok {
				t.Fatalf("%v: decoded for %d servers", c, ns+1)
			}
			seen[c] = true
		}
		if ns <= 7 {
			if want := int((ns-1)/2+1) * NBatches * NBatchMs * NBlocks; len(seen) != want {
				t.Errorf("choose(%d) picked %d configurations, not all %d", ns, len(seen), want)
			}
		}
		for c := range seen {
			peers := randomDeployment(ns, 1, false)
			configure(netAddrs(peers), c, 4)
			k := config.Conf
			if uint64(k.NServers) != c.N || uint64(k.NFaulty) != c.F || len(k.Peers) != int(c.N) ||
				k.NClients != 4 || uint64(k.ProxyBatchSize) != batchSize(c.Batch) ||
				uint64(k.LenBlockArray) != blocks(c.Blocks) ||
				uint64(k.ProxyBatchTimeout.Milliseconds()) != batchMs(c.BatchMs) || k.NMinusF != int(c.N-c.F) ||
				k.LenLedger != 10000 || k.KeyLen != int(KeyLen) {
				t.Errorf("configure(%v): %+v", c, k)
			}
			break
		}
	}
	for _, b := range [][]byte{{0, 0, 0, 0, 0}, {3, 2, 0, 0, 0}, {5, 3, 0, 0, 0}, {1, 1, 0, 0, 0},
		{3, 1, NBatches, 0, 0}, {3, 1, 0, NBatchMs, 0}, {5, 2, 0, 0, NBlocks}, {255, 255, 255, 255, 255}} {
		if c, ok := decode(b, uint64(b[0])); ok {
			t.Errorf("decode(%v) = %v", b, c)
		}
	}
	for _, n := range []uint64{0, 7, 10, 21, 109, 12345} {
		if digits(n) != strconv.FormatUint(n, 10) {
			t.Errorf("digits(%d) = %q", n, digits(n))
		}
	}
}

package swiftnet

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
	"github.com/goose-lang/primitive"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
)

// rnd is a number below n, at random.
func rnd(n uint64) uint64 {
	return primitive.RandomUint64() % n
}

// A test deployment's machines listen on loopback addresses (127.0.0.0/8 is all loopback on
// Linux, so no network namespace is needed): every address at 127.<a>.<b>.<c> for random a, b,
// c, each at a port of its own (so that the master's and the replicas' ports, where they listen
// on every local address, are no other address's: WellFormed), 1024-31767 (a replica's net/rpc
// port, 1000 above its SwiftPaxos port, stays below Linux's ephemeral range, which AddrOk
// refuses).

// addrGen hands out addresses at distinct ports; with free set, only ones that can be listened
// on now (on every local address, for the master's and the replicas').
type addrGen struct {
	ports map[uint64]bool
	free  bool
}

func newAddrGen(free bool) *addrGen {
	return &addrGen{ports: map[uint64]bool{}, free: free}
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

// next is a new address on a random loopback host at a new port; with wild, one whose port is
// free on every local address, and 1000 above too (a replica's net/rpc address).
func (g *addrGen) next(wild bool) string {
	for {
		p := 1024 + rnd(31768-1024)
		h := fmt.Sprintf("127.%d.%d.%d", 1+rnd(254), rnd(256), 1+rnd(254))
		a := fmt.Sprintf("%s:%d", h, p)
		if g.ports[p] || (wild && g.ports[p+RPCOff]) {
			continue
		}
		if g.free {
			if wild && (!listenable(fmt.Sprintf(":%d", p)) || !listenable(fmt.Sprintf(":%d", p+RPCOff))) {
				continue
			}
			if !wild && !listenable(a) {
				continue
			}
		}
		g.ports[p] = true
		if wild {
			g.ports[p+RPCOff] = true
		}
		return a
	}
}

// randomDeployment is a deployment of n replicas and m clients at random addresses (see above);
// with free, addresses that can be listened on now.
func randomDeployment(n uint64, m uint64, free bool) Deployment {
	g := newAddrGen(free)
	d := Deployment{Master: ServerAddrs{Addr: g.next(true), Conf: g.next(false)}}
	for i := uint64(0); i < n; i++ {
		d.Replicas = append(d.Replicas, ServerAddrs{Addr: g.next(true), Conf: g.next(false)})
	}
	for c := uint64(0); c < m; c++ {
		d.Clients = append(d.Clients, ClientAddrs{Serve: g.next(false), Conf: g.next(false), Start: g.next(false)})
	}
	return d
}

// clone is a copy of d whose slices f may change.
func clone(d Deployment) Deployment {
	return Deployment{Master: d.Master, Replicas: append([]ServerAddrs(nil), d.Replicas...),
		Clients: append([]ClientAddrs(nil), d.Clients...)}
}

// TestWellFormed: WellFormed accepts random deployments of every size within the bounds (1 to
// MaxReplicas replicas, 1 to MaxClients clients) and ExampleDeployment, and refuses each kind of
// malformed one (a size out of the bounds, a repeated address, an invalid one, a port shared with
// a wildcard listener).
func TestWellFormed(t *testing.T) {
	if !WellFormed(ExampleDeployment()) {
		t.Fatalf("ExampleDeployment is not well formed")
	}
	for k := 0; k < 300; k++ {
		n, m := 1+rnd(MaxReplicas), 1+rnd(MaxClients)
		if k%3 == 0 {
			n = 1 + rnd(3)
		}
		if d := randomDeployment(n, m, false); !WellFormed(d) {
			t.Fatalf("a random deployment (%d replicas, %d clients) is not well formed: %v", n, m, d)
		}
	}
	for _, nm := range [][2]uint64{{1, 1}, {MaxReplicas, 1}, {1, MaxClients}, {MaxReplicas, MaxClients}} {
		if d := randomDeployment(nm[0], nm[1], false); !WellFormed(d) {
			t.Errorf("%d replicas, %d clients refused", nm[0], nm[1])
		}
	}
	for _, nm := range [][2]uint64{{0, 1}, {1, 0}, {1, MaxClients + 1}, {MaxReplicas + 1, 1}} {
		if d := randomDeployment(nm[0], nm[1], false); WellFormed(d) {
			t.Errorf("%d replicas, %d clients passed", nm[0], nm[1])
		}
	}
	d := randomDeployment(3, 2, false)
	d.Master.Addr = "127.0.0.1:7001"
	d.Replicas[0].Addr, d.Replicas[1].Addr, d.Replicas[2].Addr = "127.0.0.1:7002", "127.0.0.2:7003", "127.0.0.3:7004"
	if !WellFormed(d) {
		t.Fatalf("the base deployment is not well formed: %v", d)
	}
	bad := func(f func(*Deployment)) Deployment {
		b := clone(d)
		f(&b)
		return b
	}
	for name, b := range map[string]Deployment{
		"the master's two addresses the same": bad(func(b *Deployment) { b.Master.Conf = b.Master.Addr }),
		"a replica's address the master's":    bad(func(b *Deployment) { b.Replicas[1].Addr = b.Master.Addr }),
		"two replicas' addresses the same":    bad(func(b *Deployment) { b.Replicas[2].Conf = b.Replicas[0].Conf }),
		"a client's address a replica's":      bad(func(b *Deployment) { b.Clients[1].Start = b.Replicas[2].Conf }),
		"a client's address a replica's rpc":  bad(func(b *Deployment) { b.Clients[1].Serve = "127.0.0.2:8003" }),
		"a client's two addresses the same":   bad(func(b *Deployment) { b.Clients[0].Conf = b.Clients[0].Serve }),
		"two clients' addresses the same":     bad(func(b *Deployment) { b.Clients[1].Serve = b.Clients[0].Serve }),
		"the master's port elsewhere":         bad(func(b *Deployment) { b.Clients[0].Conf = "127.0.0.9:7001" }),
		"a replica's port elsewhere":          bad(func(b *Deployment) { b.Master.Conf = "127.0.0.9:7003" }),
		"two replicas at one port":            bad(func(b *Deployment) { b.Replicas[1].Addr = "127.0.0.2:7002" }),
		"a replica's rpc port the master's":   bad(func(b *Deployment) { b.Replicas[1].Addr = "127.0.0.2:6001" }),
		"a replica's rpc port ephemeral":      bad(func(b *Deployment) { b.Replicas[1].Addr = "127.0.0.2:32000" }),
		"a replica's rpc port too big":        bad(func(b *Deployment) { b.Replicas[1].Addr = "127.0.0.2:65000" }),
		"an ephemeral port":                   bad(func(b *Deployment) { b.Replicas[0].Conf = "127.0.0.9:40000" }),
		"no port":                             bad(func(b *Deployment) { b.Clients[0].Serve = "127.0.0.9" }),
		"a host name":                         bad(func(b *Deployment) { b.Clients[1].Conf = "localhost:7701" }),
		"a leading zero":                      bad(func(b *Deployment) { b.Clients[0].Start = "127.0.09.1:7700" }),
		"port zero":                           bad(func(b *Deployment) { b.Replicas[1].Conf = "127.0.0.9:0" }),
		"a wildcard master":                   bad(func(b *Deployment) { b.Master.Addr = ":7001" }),
		"a replica with no port":              bad(func(b *Deployment) { b.Replicas[0].Addr = "127.0.0.1" }),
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
	malformed.Clients[0].Serve = good.Replicas[0].Addr
	done := make(chan string, 8)
	run := func(name string, f func()) {
		go func() { f(); done <- name }()
	}
	run("Orch(malformed)", func() { Orch(malformed) })
	run("Master(malformed)", func() { Master(malformed) })
	run("Replica(malformed, 0)", func() { Replica(malformed, 0) })
	run("Client(malformed, 0)", func() { Client(malformed, 0) })
	run("Replica(good, 3)", func() { Replica(good, 3) })
	run("Client(good, 2)", func() { Client(good, 2) })
	for k := 0; k < 6; k++ {
		select {
		case <-done:
		case <-time.After(5 * time.Second):
			t.Fatalf("a program did not return on a malformed deployment")
		}
	}
}

// The variables TestDeployment's children read.
const (
	roleVar   = "SWIFTNET_ROLE"   // "run": a run's child; "master", "replica <i>": a server's
	deployVar = "SWIFTNET_DEPLOY" // a server's deployment (JSON)
	runsVar   = "SWIFTNET_RUNS"   // how many runs TestDeployment makes (default 6)
	parVar    = "SWIFTNET_PAR"    // how many runs at once (default 3)
	nsVar     = "SWIFTNET_NS"     // a run's number of replicas (TestDeployment: run i has 1 + i % runMaxReplicas)
)

// runMaxReplicas and runMaxClients bound a run's deployment.
const (
	runMaxReplicas = 7
	runMaxClients  = 6
)

func envInt(name string, def int) int {
	if v, err := strconv.Atoi(os.Getenv(name)); err == nil && v > 0 {
		return v
	}
	return def
}

// TestMain runs a server's program when this binary is a server's child (one process per server:
// net/rpc's Register and HandleHTTP are per process), the tests otherwise.
func TestMain(m *testing.M) {
	role := os.Getenv(roleVar)
	if role == "master" || strings.HasPrefix(role, "replica ") {
		var d Deployment
		if err := json.Unmarshal([]byte(os.Getenv(deployVar)), &d); err != nil {
			panic(err)
		}
		if role == "master" {
			Master(d)
		} else {
			i, err := strconv.ParseUint(strings.TrimPrefix(role, "replica "), 10, 64)
			if err != nil {
				panic(err)
			}
			Replica(d, i)
		}
		os.Exit(0)
	}
	os.Exit(m.Run())
}

// TestDeployment (the non-vacuity test) makes SWIFTNET_RUNS runs, each of a random well-formed
// deployment and a random configuration and leader changes, each in a child process of its own
// (TestDeploymentRun), run i with 1 + i % runMaxReplicas replicas: porcupine must accept every
// history, and over the runs operations must be answered, some get must find a value, leader
// changes must be made, and deployments of 1 replica and of more than 2 must run.
func TestDeployment(t *testing.T) {
	if testing.Short() {
		t.Skip("each run takes about half a minute (the start-up wait StartMs, then the connects)")
	}
	if os.Getenv(roleVar) != "" {
		t.Skip("a child runs TestDeploymentRun only")
	}
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	runs, par := envInt(runsVar, 6), envInt(parVar, 3)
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
			cmd.Env = append(os.Environ(), roleVar+"=run", fmt.Sprintf("%s=%d", nsVar, 1+i%runMaxReplicas))
			out, err := cmd.CombinedOutput()
			mu.Lock()
			defer mu.Unlock()
			if err != nil {
				t.Errorf("run %d: %v\n%s", i, err, out)
				return
			}
			run := map[string]int{}
			for _, l := range strings.Split(string(out), "\n") {
				if k := strings.Index(l, "swiftnet-count "); k >= 0 {
					f := strings.Fields(l[k:])
					if len(f) == 3 {
						n, _ := strconv.Atoi(f[2])
						totals[f[1]] += n
						run[f[1]] += n
					}
				}
				if strings.Contains(l, "swiftnet: leader change:") {
					totals["leader-changes"]++
				}
			}
			t.Logf("run %d: %d of %d operations answered", i, run["answered"], run["returned"])
			if run["answered"] > 0 {
				totals["runs-answering"]++
			}
		}(i)
	}
	wg.Wait()
	t.Logf("over %d runs: %v", runs, totals)
	for _, k := range []string{"answered", "get-found", "leader-changes"} {
		if totals[k] == 0 {
			t.Errorf("no %s over %d runs", k, runs)
		}
	}
	if runs >= runMaxReplicas && (totals["N=1"] == 0 || totals["N>2"] == 0) {
		t.Errorf("over %d runs, no deployment of 1 replica or none of more than 2: %v", runs, totals)
	}
}

// TestDeploymentRun is one run of a random deployment (SWIFTNET_NS replicas, 1 to runMaxClients
// clients, at addresses free now), in this process (a child of TestDeployment): the master and the
// replicas each a child process of this one (Master(d), Replica(d, i), as the theorem's machines
// run them), the client machines here (Client(d, c)), then the orchestrator's steps (Orch's, with
// remote.Run in place of remote.Check, at K operations per client, with the answered operations
// counted).
func TestDeploymentRun(t *testing.T) {
	if os.Getenv(roleVar) != "run" {
		t.Skip("run by TestDeployment, in a process of its own")
	}
	d := randomDeployment(uint64(envInt(nsVar, 1+int(rnd(runMaxReplicas)))), 1+rnd(runMaxClients), true)
	if !WellFormed(d) {
		t.Fatalf("a random deployment is not well formed: %v", d)
	}
	js, err := json.Marshal(d)
	if err != nil {
		t.Fatal(err)
	}
	roles := []string{"master"}
	for i := range d.Replicas {
		roles = append(roles, fmt.Sprintf("replica %d", i))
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
	ns := uint64(len(d.Replicas))
	conf := choose(ns)
	configure(d, conf, plan(conf, uint64(len(d.Clients))))
	time.Sleep(time.Duration(StartMs) * time.Millisecond)
	// the answered operations, and the gets among them that found a value (a put's answer and a
	// get's of a key with no value are both "": the outputs do not tell them apart)
	counts := map[string]*atomic.Int64{"answered": {}, "get-found": {}, "returned": {}}
	cdc := Codec()
	dec := cdc.DecOut
	cdc.DecOut = func(b []byte) (any, bool) {
		o, ok := dec(b)
		if ok {
			counts["returned"].Add(1)
		}
		if ok && !o.(Out).Unknown {
			counts["answered"].Add(1)
			if o.(Out).V != "" {
				counts["get-found"].Add(1)
			}
		}
		return o, ok
	}
	if r := remote.Run(Model(), serveAddrs(d), cdc, gens(uint64(len(d.Clients))), int(K), callTime(), 0); r != porcupine.Ok {
		t.Fatalf("porcupine: %v (configuration %v, deployment %v)", r, conf, d)
	}
	select {
	case e := <-exited:
		t.Fatal(e)
	default:
	}
	nk := "N>2"
	if ns == 1 {
		nk = "N=1"
	} else if ns == 2 {
		nk = "N=2"
	}
	fmt.Printf("swiftnet-count %s 1\n", nk)
	fmt.Printf("swiftnet-count clients=%d 1\n", len(d.Clients))
	for k, v := range counts {
		fmt.Printf("swiftnet-count %s %d\n", k, v.Load())
	}
}

// TestControlPhantom (the negative control): client machines whose gets return a value nobody
// put, as a store that invents values would, are caught.
func TestControlPhantom(t *testing.T) {
	var addrs []string
	for c := uint64(0); c < 6; c++ {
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
		return Out{V: "phantom"}
	}
	for c := range addrs {
		go remote.ServeClient(c, addrs[c], func(int) any { return nil }, phantom, Codec(), callTime())
	}
	time.Sleep(200 * time.Millisecond)
	if r := remote.Run(Model(), addrs, Codec(), gens(uint64(len(addrs))), int(K), callTime(), 0); r != porcupine.Illegal {
		t.Fatalf("porcupine: %v, want Illegal", r)
	}
}

func opH(put bool, k uint64, v string, out Out, call, ret int64) porcupine.Operation {
	return porcupine.Operation{Input: In{Put: put, K: k, V: v}, Output: out, Call: call, Return: ret}
}

// The model: a sequential history is accepted, a stale get rejected, a pending put may take
// effect late or never, a value read from a pending put stays.
func TestModel(t *testing.T) {
	m := Model()
	ok := []porcupine.Operation{
		opH(true, 0, "a", Out{}, 0, 1),
		opH(false, 0, "", Out{V: "a"}, 2, 3),
		opH(false, 1, "", Out{V: ""}, 4, 5),
	}
	if !porcupine.CheckOperations(m, ok) {
		t.Fatal("sequential history rejected")
	}
	stale := []porcupine.Operation{
		opH(true, 0, "a", Out{}, 0, 1),
		opH(true, 0, "b", Out{}, 2, 3),
		opH(false, 0, "", Out{V: "a"}, 4, 5),
	}
	if porcupine.CheckOperations(m, stale) {
		t.Fatal("stale get accepted")
	}
	pend := []porcupine.Operation{
		opH(true, 0, "a", Out{Unknown: true}, 0, 1),
		opH(false, 0, "", Out{V: ""}, 2, 3),
		opH(false, 0, "", Out{V: "a"}, 4, 5),
		opH(false, 0, "", Out{V: "a"}, 6, 7),
	}
	if !porcupine.CheckOperations(m, pend) {
		t.Fatal("late pending put rejected")
	}
	back := append(pend, opH(false, 0, "", Out{V: ""}, 8, 9))
	if porcupine.CheckOperations(m, back) {
		t.Fatal("value went back after a pending put took effect")
	}
}

// gens' inputs decode as they encode, their keys are below NKeys, put values are never empty and
// no two puts put the same value.
func TestGenCodec(t *testing.T) {
	cd := Codec()
	g := gens(MaxClients)
	seen := map[string]bool{}
	for i := 0; i < 10000; i++ {
		in := g(i % int(MaxClients)).(In)
		if in.K >= NKeys || (in.Put && in.V == "") || (in.Put && seen[in.V]) {
			t.Fatalf("bad input %+v", in)
		}
		seen[in.V] = in.Put
		got, ok := cd.DecIn(cd.EncIn(in))
		if !ok || got.(In) != in {
			t.Fatalf("codec: %+v -> %+v", in, got)
		}
	}
}

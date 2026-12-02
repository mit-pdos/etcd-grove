package gryffnet

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"math"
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

	"github.com/anishathalye/porcupine"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
)

// The deployment's machines in tests are this test binary re-executed (GRYFFNET_ROLE: "master",
// "replica I" or "client C", GRYFFNET_DEP: the deployment as JSON), each in a directory of its
// own, running the real program (Master(d), Replica(d, i), Client(d, c)). Separate processes, as
// the machines are: net/rpc's DefaultServer and http's DefaultServeMux are per process (a replica
// registers with them). The orchestrator is the test, running Orch's steps with remote.Run in
// place of remote.Check (which panics on a history porcupine refuses).

const (
	roleVar = "GRYFFNET_ROLE"
	depVar  = "GRYFFNET_DEP"
	runsVar = "GRYFFNET_RUNS" // TestDeployment's number of runs (default 4)
	parVar  = "GRYFFNET_PAR"  // how many runs at once (default 2)
	nrepVar = "GRYFFNET_NREP" // the replicas of TestDeployment's runs (default: 2 to NReplicas at random)
	// the most clients a run deploys
	runMaxClients = 8
)

func TestMain(m *testing.M) {
	if role := os.Getenv(roleVar); role != "" {
		var d Deployment
		if err := json.Unmarshal([]byte(os.Getenv(depVar)), &d); err != nil {
			panic(err)
		}
		f := strings.Fields(role)
		switch f[0] {
		case "master":
			Master(d)
		case "replica":
			i, _ := strconv.ParseUint(f[1], 10, 64)
			Replica(d, i)
		case "client":
			c, _ := strconv.ParseUint(f[1], 10, 64)
			Client(d, c)
		}
		os.Exit(0)
	}
	os.Exit(m.Run())
}

func envInt(name string, def int) int {
	if v, err := strconv.Atoi(os.Getenv(name)); err == nil && v > 0 {
		return v
	}
	return def
}

func addr(ip [4]uint64, p uint64) string {
	return fmt.Sprintf("%d.%d.%d.%d:%d", ip[0], ip[1], ip[2], ip[3], p)
}

// gen draws random deployments (well formed by construction): servers' ports from servPort (a
// replica's also with its RPC port RPCOff above), clients' from cliPort, IPs from ip; every server
// port is distinct from every other port, clients' ports may repeat on different IPs.
type gen struct {
	rng      *rand.Rand
	ip       func() [4]uint64
	servPort func(rpc bool) uint64
	cliPort  func() uint64
}

func (g *gen) deployment(nc int) Deployment {
	used := map[uint64]bool{}
	fresh := func(rpc bool) uint64 {
		for {
			p := g.servPort(rpc)
			if !used[p] && (!rpc || !used[p+RPCOff]) {
				used[p] = true
				if rpc {
					used[p+RPCOff] = true
				}
				return p
			}
		}
	}
	// servers on one IP or on IPs of their own
	sameIP := g.rng.Intn(2) == 0
	ip0 := g.ip()
	sip := func() [4]uint64 {
		if sameIP {
			return ip0
		}
		return g.ip()
	}
	d := Deployment{Master: addr(sip(), fresh(false))}
	nr := uint64(2 + g.rng.Intn(int(NReplicas)-1))
	if v := envInt(nrepVar, 0); v > 0 {
		nr = uint64(v)
	}
	for i := uint64(0); i < nr; i++ {
		d.Replicas = append(d.Replicas, addr(sip(), fresh(true)))
	}
	seen := map[string]bool{}
	for _, a := range d.Addrs() {
		seen[a] = true
	}
	for len(d.Clients) < nc {
		p := g.cliPort()
		a := addr(g.ip(), p)
		if used[p] || seen[a] {
			continue
		}
		seen[a] = true
		d.Clients = append(d.Clients, a)
	}
	return d
}

// anyGen draws over the whole address space AddrOk allows.
func anyGen(rng *rand.Rand) *gen {
	port := func() uint64 {
		if rng.Intn(4) == 0 {
			return 61000 + uint64(rng.Intn(65536-61000))
		}
		return 1 + uint64(rng.Intn(32767))
	}
	return &gen{
		rng: rng,
		ip: func() [4]uint64 {
			return [4]uint64{1 + uint64(rng.Intn(223)), uint64(rng.Intn(256)), uint64(rng.Intn(256)),
				uint64(rng.Intn(256))}
		},
		servPort: func(rpc bool) uint64 {
			for {
				p := port()
				if !rpc || p+RPCOff < 32768 || (60999 < p+RPCOff && p+RPCOff <= 65535) {
					return p
				}
			}
		},
		cliPort: port,
	}
}

// TestWellFormed: random deployments within the bounds and the corners are well formed; each kind
// of malformed one is refused.
func TestWellFormed(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	g := anyGen(rng)
	for i := 0; i < 2000; i++ {
		d := g.deployment(1 + rng.Intn(40))
		if !WellFormed(d) {
			t.Fatalf("not well formed: %+v", d)
		}
	}
	ex := ExampleDeployment()
	if !WellFormed(ex) {
		t.Fatalf("ExampleDeployment not well formed: %+v", ex)
	}
	// the corners: two replicas; one client; MaxClients clients
	two := ex
	two.Replicas = ex.Replicas[:2]
	if !WellFormed(two) {
		t.Errorf("two replicas: not well formed")
	}
	one := ex
	one.Clients = ex.Clients[:1]
	if !WellFormed(one) {
		t.Errorf("one client: not well formed")
	}
	many := ex
	many.Clients = nil
	for c := uint64(0); c < MaxClients; c++ {
		many.Clients = append(many.Clients, addr([4]uint64{10, c >> 16, (c >> 8) & 255, c & 255}, 7511))
	}
	if !WellFormed(many) {
		t.Errorf("MaxClients clients: not well formed")
	}
	// clients sharing a port on different IPs, a server's IP shared with clients
	share := ex
	share.Clients = []string{"127.0.0.1:9000", "127.0.0.2:9000", "10.0.0.1:9000"}
	if !WellFormed(share) {
		t.Errorf("clients sharing a port: not well formed")
	}
	too := many
	too.Clients = append(append([]string{}, many.Clients...), "11.0.0.1:7511")
	with := func(f func(d *Deployment)) Deployment {
		d := Deployment{Master: ex.Master, Replicas: append([]string{}, ex.Replicas...),
			Clients: append([]string{}, ex.Clients...)}
		f(&d)
		return d
	}
	bad := map[string]Deployment{
		"no replica":     with(func(d *Deployment) { d.Replicas = nil }),
		"one replica":    with(func(d *Deployment) { d.Replicas = d.Replicas[:1] }),
		"four replicas":  with(func(d *Deployment) { d.Replicas = append(d.Replicas, "127.0.0.1:7505") }),
		"no client":      with(func(d *Deployment) { d.Clients = nil }),
		"too many":       too,
		"empty":          {},
		"client twice":   with(func(d *Deployment) { d.Clients[1] = d.Clients[0] }),
		"replica twice":  with(func(d *Deployment) { d.Replicas[1] = d.Replicas[0] }),
		"client=master":  with(func(d *Deployment) { d.Clients[0] = d.Master }),
		"client=replica": with(func(d *Deployment) { d.Clients[0] = d.Replicas[2] }),
		"master=replica": with(func(d *Deployment) { d.Master = d.Replicas[0] }),
		"client=rpc":     with(func(d *Deployment) { d.Clients[0] = RPCAddr(d.Replicas[0]) }),
		"replica=rpc":    with(func(d *Deployment) { d.Replicas[1] = RPCAddr(d.Replicas[0]) }),
		"master=rpc":     with(func(d *Deployment) { d.Master = RPCAddr(d.Replicas[2]) }),
		"rpc ephemeral":  with(func(d *Deployment) { d.Replicas[0] = "127.0.0.1:31800" }),
		"rpc too high":   with(func(d *Deployment) { d.Replicas[0] = "127.0.0.1:65000" }),
		"master's port":  with(func(d *Deployment) { d.Clients[0] = "10.0.0.1:7501" }),
		"replica's port": with(func(d *Deployment) { d.Clients[0] = "10.0.0.1:7503" }),
		"rpc's port":     with(func(d *Deployment) { d.Clients[0] = "10.0.0.1:8504" }),
		"servers' port":  with(func(d *Deployment) { d.Replicas[1] = "10.0.0.1:7501" }),
		"ephemeral":      with(func(d *Deployment) { d.Clients[0] = "127.0.0.1:40000" }),
		"no port":        with(func(d *Deployment) { d.Clients[0] = "127.0.0.1" }),
		"empty port":     with(func(d *Deployment) { d.Clients[0] = "127.0.0.1:" }),
		"host name":      with(func(d *Deployment) { d.Master = "localhost:7501" }),
		"leading zero":   with(func(d *Deployment) { d.Replicas[0] = "127.0.0.01:7502" }),
		"port 0":         with(func(d *Deployment) { d.Clients[0] = "127.0.0.1:0" }),
		"empty address":  with(func(d *Deployment) { d.Clients[0] = "" }),
		"octet 256":      with(func(d *Deployment) { d.Clients[0] = "127.0.256.1:7511" }),
		"class E":        with(func(d *Deployment) { d.Clients[0] = "240.0.0.1:7511" }),
		"first octet 0":  with(func(d *Deployment) { d.Replicas[2] = "0.0.0.1:7504" }),
		"wildcard":       with(func(d *Deployment) { d.Master = ":7501" }),
	}
	for name, d := range bad {
		if WellFormed(d) {
			t.Errorf("%s: well formed: %+v", name, d)
		}
	}
}

// returns runs f and fails unless it returns within a second.
func returns(t *testing.T, name string, f func()) {
	done := make(chan bool)
	go func() { f(); done <- true }()
	select {
	case <-done:
	case <-time.After(time.Second):
		t.Errorf("%s does not return", name)
	}
}

// TestBadDeployment: every program returns at once on a malformed deployment, and the client and
// replica programs on an index that is no machine's.
func TestBadDeployment(t *testing.T) {
	ex := ExampleDeployment()
	bads := []Deployment{{}, {Master: ex.Master, Replicas: ex.Replicas}, {Master: ex.Master,
		Replicas: ex.Replicas[:1], Clients: ex.Clients}, {Master: "localhost:1", Replicas: ex.Replicas,
		Clients: ex.Clients}}
	for _, d := range bads {
		returns(t, "Orch", func() { Orch(d) })
		returns(t, "Master", func() { Master(d) })
		returns(t, "Replica", func() { Replica(d, 0) })
		returns(t, "Client", func() { Client(d, 0) })
	}
	returns(t, "Replica(NReplicas)", func() { Replica(ex, NReplicas) })
	returns(t, "Client(len)", func() { Client(ex, uint64(len(ex.Clients))) })
	returns(t, "Client(huge)", func() { Client(ex, math.MaxUint64) })
}

// The ports the runs of this process took (runs at once must not share one).
var (
	portsMu sync.Mutex
	ports   = map[uint64]bool{}
)

// freePort reports whether a (":p": port p on every local address) is free.
func freePort(a string) bool {
	l, err := net.Listen("tcp", a)
	if err != nil {
		return false
	}
	l.Close()
	return true
}

// loopbackGen draws over loopback addresses (127.0.0.0/8, every one local) with ports below
// Linux's ephemeral range that are free (a server's on every local address) and taken by no other
// run of this process.
func loopbackGen(rng *rand.Rand) *gen {
	take := func(ps ...uint64) bool {
		portsMu.Lock()
		defer portsMu.Unlock()
		for _, p := range ps {
			if ports[p] {
				return false
			}
		}
		for _, p := range ps {
			ports[p] = true
		}
		return true
	}
	port := func() uint64 { return 20000 + uint64(rng.Intn(11000)) }
	return &gen{
		rng: rng,
		ip: func() [4]uint64 {
			return [4]uint64{127, uint64(rng.Intn(256)), uint64(rng.Intn(256)), 1 + uint64(rng.Intn(254))}
		},
		servPort: func(rpc bool) uint64 {
			for {
				p := port()
				if !rpc && freePort(fmt.Sprintf(":%d", p)) && take(p) {
					return p
				}
				if rpc && freePort(fmt.Sprintf(":%d", p)) && freePort(fmt.Sprintf(":%d", p+RPCOff)) &&
					take(p, p+RPCOff) {
					return p
				}
			}
		},
		cliPort: func() uint64 {
			for {
				p := port()
				if freePort(fmt.Sprintf(":%d", p)) && take(p) {
					return p
				}
			}
		},
	}
}

// run deploys d's machines as processes, runs the orchestrator's steps with ops operations per
// client, and returns porcupine's verdict and the answered operations' counts by kind. It kills its
// machines when it returns (not at the test's end: t is TestDeployment's, and a long test's runs
// would otherwise keep every earlier run's machines alive, 1 + 2..3 + 1..8 processes each).
func run(t *testing.T, d Deployment, ops int) (porcupine.CheckResult, map[string]int64) {
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	dep, _ := json.Marshal(d)
	type exit struct {
		role string
		err  error
		out  string
	}
	roles := []string{"master"}
	for i := range d.Replicas {
		roles = append(roles, fmt.Sprintf("replica %d", i))
	}
	for c := range d.Clients {
		roles = append(roles, fmt.Sprintf("client %d", c))
	}
	exited := make(chan exit, len(roles))
	var procs []*os.Process
	waited := 0 // the machines' exits already read from exited
	defer func() {
		for _, p := range procs {
			p.Kill()
		}
		for ; waited < len(procs); waited++ {
			<-exited
		}
	}()
	for _, role := range roles {
		cmd := exec.Command(exe, "-test.run=^$")
		cmd.Dir = t.TempDir()
		cmd.Env = append(os.Environ(), roleVar+"="+role, depVar+"="+string(dep))
		var out bytes.Buffer
		cmd.Stdout = io.Discard
		cmd.Stderr = &out
		if testing.Verbose() && os.Getenv("GRYFFNET_LOG") != "" {
			cmd.Stderr = io.MultiWriter(os.Stderr, &out)
		}
		if err := cmd.Start(); err != nil {
			t.Fatal(err)
		}
		procs = append(procs, cmd.Process)
		t.Cleanup(func() { cmd.Process.Kill() }) // a backstop: run kills it when it returns
		go func(role string) {
			err := cmd.Wait()
			exited <- exit{role, err, out.String()}
		}(role)
	}
	for _, a := range d.Clients {
		for start := time.Now(); ; {
			if c, err := net.Dial("tcp", a); err == nil {
				c.Close()
				break
			}
			if time.Since(start) > 30*time.Second {
				t.Fatalf("client machine %s does not listen", a)
			}
			time.Sleep(50 * time.Millisecond)
		}
	}
	g := &gens{mu: new(sync.Mutex), n: make([]uint64, len(d.Clients))}
	cdc := Codec()
	decOut := cdc.DecOut
	var found atomic.Int64
	var answered atomic.Int64
	cdc.DecOut = func(b []byte) (any, bool) {
		o, ok := decOut(b)
		if ok && !o.(Out).Unknown {
			answered.Add(1)
			if o.(Out).V != 0 {
				found.Add(1)
			}
		}
		return o, ok
	}
	r := remote.Run(Model(), d.Clients, cdc, func(c int) any { return g.next(c) }, ops, attempt(), 0)
	select {
	case e := <-exited:
		waited++
		t.Errorf("machine %s ended (%v):\n%s", e.role, e.err, e.out)
	default:
	}
	res := map[string]int64{"answered": answered.Load(), "read-found": found.Load()}
	return r, res
}

// TestDeployment (non-vacuity): GRYFFNET_RUNS runs, GRYFFNET_PAR at once, each a random well-formed
// deployment of 2 to NReplicas replicas (GRYFFNET_NREP: that many) and 1 to runMaxClients clients on
// loopback addresses, its machines the real programs, each 1 to K operations per client: porcupine
// accepts every history, and every run answers operations (no machine stuck at its start).
func TestDeployment(t *testing.T) {
	runs, par := envInt(runsVar, 4), envInt(parVar, 2)
	var mu sync.Mutex
	totals := map[string]int64{}
	sem := make(chan bool, par)
	var wg sync.WaitGroup
	for i := 0; i < runs; i++ {
		wg.Add(1)
		sem <- true
		go func(i int) {
			defer wg.Done()
			defer func() { <-sem }()
			rng := rand.New(rand.NewSource(time.Now().UnixNano() + int64(i)))
			d := loopbackGen(rng).deployment(1 + rng.Intn(runMaxClients))
			if !WellFormed(d) {
				t.Errorf("run %d: a random deployment is not well formed: %+v", i, d)
				return
			}
			ops := 1 + rng.Intn(int(K))
			t0 := time.Now()
			r, res := run(t, d, ops)
			mu.Lock()
			defer mu.Unlock()
			t.Logf("run %d: %d replicas, %d clients, %d ops each, %d answered (%d reads found a value), %v: %v",
				i, len(d.Replicas), len(d.Clients), ops, res["answered"], res["read-found"], time.Since(t0).Round(time.Second), d)
			if r != porcupine.Ok {
				t.Errorf("run %d: porcupine: %v (deployment %+v)", i, r, d)
			}
			if res["answered"] == 0 {
				t.Errorf("run %d: no operation answered (deployment %+v)", i, d)
			}
			totals["runs"]++
			totals["clients"] += int64(len(d.Clients))
			totals["ops"] += int64(len(d.Clients) * ops)
			for k, v := range res {
				totals[k] += v
			}
		}(i)
	}
	wg.Wait()
	t.Logf("over %d runs: %v", runs, totals)
	if totals["read-found"] == 0 {
		t.Errorf("no read found a value over %d runs", runs)
	}
}

// TestControlPhantom (the negative control): client machines whose reads return a value nobody
// wrote, as a register that invents values would, are caught.
func TestControlPhantom(t *testing.T) {
	const nc = 6
	var addrs []string
	for c := 0; c < nc; c++ {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		addrs = append(addrs, l.Addr().String())
		l.Close()
	}
	phantom := func(sys any, in any) any {
		if in.(In).Op == OpRead {
			return Out{V: 987654321}
		}
		return Out{}
	}
	for c := range addrs {
		go remote.ServeClient(c, addrs[c], func(int) any { return nil }, phantom, Codec(), attempt())
	}
	time.Sleep(200 * time.Millisecond)
	g := &gens{mu: new(sync.Mutex), n: make([]uint64, nc)}
	if r := remote.Run(Model(), addrs, Codec(), func(c int) any { return g.next(c) }, int(K), attempt(), 0); r != porcupine.Illegal {
		t.Fatalf("porcupine: %v, want Illegal", r)
	}
}

// TestModel checks the model's verdicts on small histories.
func TestModel(t *testing.T) {
	m := Model()
	op := func(c int, in In, o Out, t0, t1 int64) porcupine.Operation {
		return porcupine.Operation{ClientId: c, Input: in, Output: o, Call: t0, Return: t1}
	}
	w := func(v int64) In { return In{Op: OpWrite, A: v} }
	cas := func(a, b int64) In { return In{Op: OpCAS, A: a, B: b} }
	rd := In{Op: OpRead}
	unk := Out{Unknown: true}
	cases := []struct {
		name string
		h    []porcupine.Operation
		ok   bool
	}{
		{"init", []porcupine.Operation{op(0, rd, Out{V: 0}, 0, 1)}, true},
		{"init bad", []porcupine.Operation{op(0, rd, Out{V: 1}, 0, 1)}, false},
		{"write read", []porcupine.Operation{op(0, w(5), Out{}, 0, 1), op(1, rd, Out{V: 5}, 2, 3)}, true},
		{"stale", []porcupine.Operation{op(0, w(5), Out{}, 0, 1), op(1, rd, Out{V: 0}, 2, 3)}, false},
		{"cas", []porcupine.Operation{op(0, w(5), Out{}, 0, 1), op(0, cas(5, 6), Out{}, 2, 3),
			op(1, rd, Out{V: 6}, 4, 5)}, true},
		{"cas no", []porcupine.Operation{op(0, w(5), Out{}, 0, 1), op(0, cas(4, 6), Out{}, 2, 3),
			op(1, rd, Out{V: 6}, 4, 5)}, false},
		{"pending late", []porcupine.Operation{op(0, w(5), unk, 0, 1), op(1, rd, Out{V: 0}, 2, 3),
			op(1, rd, Out{V: 5}, 4, 5)}, true},
		{"pending once", []porcupine.Operation{op(0, w(5), unk, 0, 1), op(1, rd, Out{V: 5}, 2, 3),
			op(1, w(7), Out{}, 4, 5), op(1, rd, Out{V: 5}, 6, 7)}, false},
		{"pending cas", []porcupine.Operation{op(0, w(5), Out{}, 0, 1), op(1, cas(5, 9), unk, 2, 3),
			op(0, w(5), Out{}, 4, 5), op(1, rd, Out{V: 9}, 6, 7)}, true},
		{"unknown read", []porcupine.Operation{op(0, rd, unk, 0, 1), op(1, rd, Out{V: 0}, 2, 3)}, true},
	}
	for _, tc := range cases {
		if got := porcupine.CheckOperations(m, tc.h); got != tc.ok {
			t.Errorf("%s: got %v, want %v", tc.name, got, tc.ok)
		}
	}
}

// Gen's inputs: per client a write, a read, a compare-and-swap, a read; values distinct and not 0,
// over many clients.
func TestGen(t *testing.T) {
	seen := map[int64]bool{0: true}
	for c := uint64(0); c < 1000; c++ {
		for j := uint64(0); j < K; j++ {
			in := Gen(c, j)
			switch j % 4 {
			case 0:
				if in.Op != OpWrite || seen[in.A] {
					t.Errorf("Gen(%d, %d) = %+v", c, j, in)
				}
				seen[in.A] = true
			case 2:
				if in.Op != OpCAS || seen[in.B] || in.A == 0 {
					t.Errorf("Gen(%d, %d) = %+v", c, j, in)
				}
				seen[in.B] = true
			default:
				if in.Op != OpRead {
					t.Errorf("Gen(%d, %d) = %+v", c, j, in)
				}
			}
		}
	}
}

// Op on a deployment where nothing listens: every operation's outcome is unknown.
func TestOpNoServer(t *testing.T) {
	var reps []string
	for i := uint64(0); i < NReplicas; i++ {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		reps = append(reps, l.Addr().String())
		l.Close()
	}
	const nc = 6
	for c := uint64(0); c < nc; c++ {
		s := newSys(reps, nc, c)
		s.started = true
		for j := uint64(0); j < K; j++ {
			if o := Op(s, Gen(c, j)); !o.(Out).Unknown {
				t.Errorf("Op(%d, %v) = %v with no server", c, Gen(c, j), o)
			}
		}
	}
}

// Every input and output crosses the remote wire: the codec gives back Gen's inputs, the extreme
// values' and the register's outputs, each within MaxLen.
func TestCodec(t *testing.T) {
	cdc := Codec()
	vals := []int64{0, 1, -1, math.MaxInt64, math.MinInt64, 1 << 32}
	var ins []In
	for c := uint64(0); c < 100; c++ {
		for j := uint64(0); j < K; j++ {
			ins = append(ins, Gen(c, j))
		}
	}
	outs := []Out{{}, {Unknown: true}}
	for _, a := range vals {
		ins = append(ins, In{Op: OpWrite, A: a})
		outs = append(outs, Out{V: a})
		for _, b := range vals {
			ins = append(ins, In{Op: OpCAS, A: a, B: b})
		}
	}
	for _, in := range ins {
		b := cdc.EncIn(in)
		if uint64(len(b)) > remote.MaxLen {
			t.Errorf("%+v: %d bytes", in, len(b))
		}
		if x, ok := cdc.DecIn(b); !ok || x.(In) != in {
			t.Errorf("%+v: decoded %v, %v", in, x, ok)
		}
	}
	for _, o := range outs {
		if x, ok := cdc.DecOut(cdc.EncOut(o)); !ok || x.(Out) != o {
			t.Errorf("%+v: decoded %v, %v", o, x, ok)
		}
	}
}

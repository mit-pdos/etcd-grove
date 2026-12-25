package quepaxanet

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
// Linux, so no network namespace is needed), each at 127.<a>.<b>.<c> for random a, b, c, every port
// 1024-32767 (outside Linux's ephemeral range, which AddrOk refuses). A server's recorder is on its
// proxy's host. The proxies' and recorders' ports (where QuePaxa listens at the wildcard
// 0.0.0.0:<port>) are the port of no other address of the deployment (portAlone), nor of any other
// deployment this process made (parallel runs listen at once); the other addresses may share ports
// across hosts.

// portSet is the ports deployments have used: the wildcard ports, and every port.
type portSet struct {
	mu   sync.Mutex
	wild map[uint64]bool
	any  map[uint64]bool
}

func newPortSet() *portSet {
	return &portSet{wild: map[uint64]bool{}, any: map[uint64]bool{}}
}

// livePorts is the ports of every deployment of this process that runs (free).
var livePorts = newPortSet()

// addrGen hands out the addresses of one deployment; with free set, only ones that can be listened
// on now, and ports shared with the other deployments that run (livePorts).
type addrGen struct {
	seen  map[string]bool
	free  bool
	ports *portSet
}

func newAddrGen(free bool) *addrGen {
	ps := newPortSet()
	if free {
		ps = livePorts
	}
	return &addrGen{seen: map[string]bool{}, free: free, ports: ps}
}

func randPort() uint64 { return 1024 + rnd(32768-1024) }

func randHost() string {
	return fmt.Sprintf("127.%d.%d.%d", 1+rnd(254), rnd(256), 1+rnd(254))
}

// canListen says whether a can be listened on now.
func canListen(a string) bool {
	l, err := net.Listen("tcp", a)
	if err != nil {
		return false
	}
	l.Close()
	return true
}

// wildPort is a new wildcard port: no deployment of this process has used it (with free, it can
// be listened on at 0.0.0.0).
func (g *addrGen) wildPort() uint64 {
	ports := g.ports
	ports.mu.Lock()
	defer ports.mu.Unlock()
	for {
		p := randPort()
		if !ports.any[p] && (!g.free || canListen(fmt.Sprintf("0.0.0.0:%d", p))) {
			ports.wild[p] = true
			ports.any[p] = true
			return p
		}
	}
}

// at is a new address on host h at a port no deployment of this process uses as a wildcard's (h
// "": a random host).
func (g *addrGen) at(h string) string {
	ports := g.ports
	ports.mu.Lock()
	defer ports.mu.Unlock()
	for {
		hh := h
		if hh == "" {
			hh = randHost()
		}
		p := randPort()
		a := fmt.Sprintf("%s:%d", hh, p)
		if !ports.wild[p] && !g.seen[a] && (!g.free || canListen(a)) {
			g.seen[a] = true
			ports.any[p] = true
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
		h := randHost()
		px := fmt.Sprintf("%s:%d", h, g.wildPort())
		rc := fmt.Sprintf("%s:%d", h, g.wildPort())
		g.seen[px], g.seen[rc] = true, true
		d.Servers = append(d.Servers, ServerAddrs{Proxy: px, Recorder: rc, Conf: g.at("")})
	}
	for c := uint64(0); c < m; c++ {
		d.Clients = append(d.Clients, ClientAddrs{Client: g.at(""), Conf: g.at(""), Serve: g.at("")})
	}
	return d
}

// clone is a copy of d whose slices f may change.
func clone(d Deployment) Deployment {
	return Deployment{Servers: append([]ServerAddrs(nil), d.Servers...),
		Clients: append([]ClientAddrs(nil), d.Clients...)}
}

// maxClients is the most clients a deployment of n servers may have (n*m*K below MaxSlots).
func maxClients(n uint64) uint64 {
	return (MaxSlots - 1) / (n * K)
}

// TestWellFormed: WellFormed accepts random deployments of every size within the bounds (1 to
// MaxServers servers, 1 to maxClients(n) clients) and ExampleDeployment, and refuses each kind of
// malformed one (a size out of the bounds, a repeated address, an invalid one, a recorder off its
// proxy's host, a wildcard's port used by another address).
func TestWellFormed(t *testing.T) {
	if !WellFormed(ExampleDeployment()) {
		t.Fatalf("ExampleDeployment is not well formed")
	}
	for k := 0; k < 200; k++ {
		n := MinServers + rnd(MaxServers-MinServers+1)
		m := 1 + rnd(maxClients(n))
		if k%2 == 0 {
			n, m = MinServers+rnd(8), 1+rnd(8)
		}
		if d := randomDeployment(n, m, false); !WellFormed(d) {
			t.Fatalf("a random deployment (%d servers, %d clients) is not well formed: %v", n, m, d)
		}
	}
	for _, nm := range [][2]uint64{{MinServers, 1}, {MaxServers, 1}, {MinServers, maxClients(MinServers)}, {MaxServers, maxClients(MaxServers)}} {
		if d := randomDeployment(nm[0], nm[1], false); !WellFormed(d) {
			t.Errorf("%d servers, %d clients refused", nm[0], nm[1])
		}
	}
	for _, nm := range [][2]uint64{{0, 1}, {MinServers - 1, 1}, {MinServers, 0}, {MaxServers + 1, 1}, {MinServers, maxClients(MinServers) + 1},
		{MaxServers, maxClients(MaxServers) + 1}, {7, maxClients(7) + 1}} {
		if d := randomDeployment(nm[0], nm[1], false); WellFormed(d) {
			t.Errorf("%d servers, %d clients passed", nm[0], nm[1])
		}
	}
	if maxClients(MinServers) != 49999 || maxClients(MaxServers) != 196 {
		t.Errorf("maxClients: %d, %d", maxClients(MinServers), maxClients(MaxServers))
	}
	d := randomDeployment(3, 2, false)
	d.Servers[0] = ServerAddrs{Proxy: "127.0.0.1:7001", Recorder: "127.0.0.1:7101", Conf: "127.0.0.1:7201"}
	d.Clients[0] = ClientAddrs{Client: "127.0.0.2:7202", Conf: "127.0.0.3:7202", Serve: "127.0.0.4:7202"}
	if !WellFormed(d) {
		t.Fatalf("the base deployment is not well formed: %v", d)
	}
	bad := func(f func(*Deployment)) Deployment {
		b := clone(d)
		f(&b)
		return b
	}
	for name, b := range map[string]Deployment{
		"servers in another order":                          bad(func(b *Deployment) { b.Servers[0], b.Servers[1] = b.Servers[1], b.Servers[0] }),
		"a client's address at another's port, other hosts": bad(func(b *Deployment) { b.Clients[1].Serve = "127.0.0.5:7202" }),
		"two servers on one host": bad(func(b *Deployment) {
			b.Servers[1] = ServerAddrs{Proxy: "127.0.0.1:7002", Recorder: "127.0.0.1:7102", Conf: "127.0.0.1:7302"}
		}),
	} {
		if !WellFormed(b) {
			t.Errorf("%s: refused (%v)", name, b)
		}
	}
	for name, b := range map[string]Deployment{
		"a server's two addresses the same": bad(func(b *Deployment) { b.Servers[1].Conf = b.Servers[1].Proxy }),
		"two servers' addresses the same":   bad(func(b *Deployment) { b.Servers[2].Conf = b.Servers[0].Conf }),
		"a client's address a server's":     bad(func(b *Deployment) { b.Clients[1].Client = b.Servers[2].Conf }),
		"a client's two addresses the same": bad(func(b *Deployment) { b.Clients[0].Conf = b.Clients[0].Serve }),
		"two clients' addresses the same":   bad(func(b *Deployment) { b.Clients[1].Serve = b.Clients[0].Serve }),
		"a recorder off its proxy's host":   bad(func(b *Deployment) { b.Servers[0].Recorder = "127.0.0.9:7101" }),
		"a proxy's port at another host":    bad(func(b *Deployment) { b.Servers[0].Conf = "127.0.0.7:7001" }),
		"a recorder's port at a client":     bad(func(b *Deployment) { b.Clients[1].Conf = "127.0.0.8:7101" }),
		"two proxies at one port":           bad(func(b *Deployment) { b.Servers[1].Proxy = "127.0.0.6:7001"; b.Servers[1].Recorder = "127.0.0.6:7111" }),
		"a proxy at its recorder's port":    bad(func(b *Deployment) { b.Servers[1].Recorder = "127.0.0.9:7101" }),
		"an ephemeral port":                 bad(func(b *Deployment) { b.Servers[0].Conf = "127.0.0.9:40000" }),
		"no port":                           bad(func(b *Deployment) { b.Clients[0].Serve = "127.0.0.9" }),
		"a host name":                       bad(func(b *Deployment) { b.Clients[1].Conf = "localhost:7701" }),
		"a leading zero":                    bad(func(b *Deployment) { b.Clients[0].Client = "127.0.09.1:7700" }),
		"port zero":                         bad(func(b *Deployment) { b.Servers[1].Conf = "127.0.0.9:0" }),
		"a wildcard proxy":                  bad(func(b *Deployment) { b.Servers[0].Proxy = "0.0.0.0:7001" }),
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
	malformed.Clients[0].Serve = good.Servers[0].Conf
	big := randomDeployment(MaxServers, maxClients(MaxServers)+1, false)
	done := make(chan string, 8)
	run := func(name string, f func()) {
		go func() { f(); done <- name }()
	}
	run("Orch(malformed)", func() { Orch(malformed) })
	run("Server(malformed, 0)", func() { Server(malformed, 0) })
	run("Client(malformed, 0)", func() { Client(malformed, 0) })
	run("Orch(big)", func() { Orch(big) })
	run("Server(big, 0)", func() { Server(big, 0) })
	run("Client(big, 0)", func() { Client(big, 0) })
	run("Server(good, 3)", func() { Server(good, 3) })
	run("Client(good, 2)", func() { Client(good, 2) })
	for k := 0; k < 8; k++ {
		select {
		case <-done:
		case <-time.After(5 * time.Second):
			t.Fatalf("a program did not return on a malformed deployment")
		}
	}
}

// proxyVars are the variables proxyEnvSet reads.
var proxyVars = []string{"HTTP_PROXY", "http_proxy", "HTTPS_PROXY", "https_proxy"}

// TestServerProxyRefused: with any proxy variable set, proxyEnvSet is true and Server returns at once on
// a well-formed deployment, before it listens at its configuration address; with none set (TestMain
// unsets them) proxyEnvSet is false, and the same Server listens there (non-vacuity: the check is
// what stops it).
func TestServerProxyRefused(t *testing.T) {
	if proxyEnvSet() {
		t.Fatal("proxyEnvSet with no proxy variable set")
	}
	for _, k := range proxyVars {
		t.Run(k, func(t *testing.T) {
			t.Setenv(k, "http://10.9.9.9:3128")
			if !proxyEnvSet() {
				t.Fatalf("proxyEnvSet false with %s set", k)
			}
			d := randomDeployment(1, 1, true)
			done := make(chan bool)
			go func() { Server(d, 0); close(done) }()
			select {
			case <-done:
			case <-time.After(5 * time.Second):
				t.Fatalf("Server did not return with %s set", k)
			}
			if !canListen(d.Servers[0].Conf) {
				t.Fatalf("Server listened at %s with %s set", d.Servers[0].Conf, k)
			}
		})
	}
	d := randomDeployment(1, 1, true)
	go Server(d, 0) // waits for a configuration for the rest of the tests
	for i := 0; i < 100; i++ {
		c, err := net.Dial("tcp", d.Servers[0].Conf)
		if err == nil {
			c.Close()
			return
		}
		time.Sleep(50 * time.Millisecond)
	}
	t.Fatalf("Server does not listen at %s with no proxy variable set", d.Servers[0].Conf)
}

// encodeDep and decodeDep carry a deployment to a node's process (QPNET_DEP): the servers'
// "proxy,recorder,conf" joined by ";", "|", the clients' "client,conf,serve" joined by ";".
func encodeDep(d Deployment) string {
	var ss, cs []string
	for _, s := range d.Servers {
		ss = append(ss, s.Proxy+","+s.Recorder+","+s.Conf)
	}
	for _, c := range d.Clients {
		cs = append(cs, c.Client+","+c.Conf+","+c.Serve)
	}
	return strings.Join(ss, ";") + "|" + strings.Join(cs, ";")
}

func decodeDep(e string) Deployment {
	var d Deployment
	sc := strings.Split(e, "|")
	for _, s := range strings.Split(sc[0], ";") {
		f := strings.Split(s, ",")
		d.Servers = append(d.Servers, ServerAddrs{Proxy: f[0], Recorder: f[1], Conf: f[2]})
	}
	for _, c := range strings.Split(sc[1], ";") {
		f := strings.Split(c, ",")
		d.Clients = append(d.Clients, ClientAddrs{Client: f[0], Conf: f[1], Serve: f[2]})
	}
	return d
}

// TestMain: a process with QPNET_NODE set is one machine of a run of TestDeployment, of the
// deployment QPNET_DEP: "s<i>" server i (Server), "c<c>" client c (Client, or with QPNET_CHECKS=1
// the client machine with the stress test's checks, runClient(d, c, true)). It never returns.
func TestMain(m *testing.M) {
	if node := os.Getenv("QPNET_NODE"); node != "" {
		d := decodeDep(os.Getenv("QPNET_DEP"))
		k, err := strconv.ParseUint(node[1:], 10, 64)
		if err != nil {
			panic(err)
		}
		if node[0] == 's' {
			Server(d, k)
		} else if os.Getenv("QPNET_CHECKS") == "1" {
			if WellFormed(d) {
				runClient(d, k, true)
			}
		} else {
			Client(d, k)
		}
		panic("quepaxanet: a machine's program returned on a well-formed deployment")
	}
	// The machines inherit this process's environment: GRPC_BINARY_LOG_FILTER unset, as the
	// theorem's initial-state assumption says (grpc's binary logging off), and no proxy, with which a
	// server returns at once (proxyEnvSet).
	os.Unsetenv("GRPC_BINARY_LOG_FILTER")
	for _, k := range proxyVars {
		os.Unsetenv(k)
	}
	os.Exit(m.Run())
}

// The variables TestDeployment reads.
const (
	runsVar   = "QPNET_RUNS"   // how many runs (default 6)
	parVar    = "QPNET_PAR"    // how many runs at once (default 3)
	confVar   = "QPNET_CONF"   // a configuration for every run, "serverMode,pipeline,epoch,timeoutUs" (default: choose's)
	checksVar = "QPNET_CHECKS" // "0": the client machines without the stress test's checks (default: with)
)

// runMaxServers and runMaxClients bound a run's deployment.
const (
	runMaxServers = 7
	runMaxClients = 5
)

func envInt(name string, def int) int {
	if v, err := strconv.Atoi(os.Getenv(name)); err == nil && v > 0 {
		return v
	}
	return def
}

// testConf is QPNET_CONF's configuration of ns replicas if set, else one choose(ns) picks.
func testConf(t *testing.T, ns uint64) Conf {
	e := os.Getenv(confVar)
	if e == "" {
		return choose(ns)
	}
	v := []byte{byte(ns)}
	for i, f := range strings.Split(e, ",") {
		x, err := strconv.ParseUint(f, 10, 64)
		if err != nil {
			t.Fatalf("%s %q", confVar, e)
		}
		if i == 3 {
			x /= 5000
		}
		v = append(v, byte(x))
	}
	if len(v) != confLen {
		t.Fatalf("%s %q is not a configuration", confVar, e)
	}
	c, ok := decode(v, ns)
	if !ok {
		t.Fatalf("%s %q is not a configuration", confVar, e)
	}
	return c
}

// runDeployment is one run of TestDeployment: n servers and m clients at random addresses free
// now, each machine a process of its own (this test binary, TestMain's QPNET_NODE), as the
// theorem's machines run Server(d, i) and Client(d, c); then the orchestrator's steps here (Orch's,
// with remote.Run in place of remote.Check, at K operations per client). It adds the run's counts
// to totals.
func runDeployment(t *testing.T, i int, n uint64, m uint64, add func(string, int)) {
	d := randomDeployment(n, m, true)
	if !WellFormed(d) {
		t.Errorf("run %d: a random deployment is not well formed: %v", i, d)
		return
	}
	checks := os.Getenv(checksVar) != "0"
	type exit struct {
		node string
		err  error
		out  string
	}
	var nodes []string
	for k := uint64(0); k < n; k++ {
		nodes = append(nodes, fmt.Sprintf("s%d", k))
	}
	for c := uint64(0); c < m; c++ {
		nodes = append(nodes, fmt.Sprintf("c%d", c))
	}
	exited := make(chan exit, len(nodes))
	var cmds []*exec.Cmd
	defer func() {
		for _, cmd := range cmds {
			cmd.Process.Kill()
		}
	}()
	for _, node := range nodes {
		cmd := exec.Command(os.Args[0], "-test.run=^$")
		cmd.Env = append(os.Environ(), "QPNET_NODE="+node, "QPNET_DEP="+encodeDep(d),
			fmt.Sprintf("QPNET_CHECKS=%d", map[bool]int{false: 0, true: 1}[checks]))
		var out bytes.Buffer
		cmd.Stdout = io.Discard
		cmd.Stderr = &out
		if err := cmd.Start(); err != nil {
			t.Fatal(err)
		}
		cmds = append(cmds, cmd)
		go func(node string) {
			err := cmd.Wait()
			exited <- exit{node, err, out.String()}
		}(node)
	}
	conf := testConf(t, n)
	Configure(d, conf)
	time.Sleep(time.Duration(StartMs) * time.Millisecond)
	var known, found atomic.Int64
	cdc := Codec()
	dec := cdc.DecOut
	cdc.DecOut = func(b []byte) (any, bool) {
		o, ok := dec(b)
		if ok && !o.(Out).Unknown {
			known.Add(1)
			if o.(Out).Found {
				found.Add(1)
			}
		}
		return o, ok
	}
	r := remote.Run(Model(), serveAddrs(d), cdc, Gens(m), int(K), attempt(m), 0)
	// The machines never return: one that ended (a panic) fails the test even when the clients'
	// history checked.
	select {
	case e := <-exited:
		t.Errorf("run %d: node %s ended (%v):\n%s", i, e.node, e.err, e.out)
		return
	default:
	}
	if r != porcupine.Ok {
		t.Errorf("run %d (%d servers, %d clients, %s): porcupine: %v", i, n, m, conf, r)
		return
	}
	t.Logf("run %d: %d servers, %d clients, %s: %d of %d operations answered, %d gets found a value",
		i, n, m, conf, known.Load(), m*K, found.Load())
	add("answered", int(known.Load()))
	add("found", int(found.Load()))
	add("runs", 1)
	if n <= 2 {
		add("N<=2", 1)
	} else {
		add("N>2", 1)
	}
}

// TestDeployment (the non-vacuity test) makes QPNET_RUNS runs (QPNET_PAR at once), run i of a
// random well-formed deployment of MinServers + i % (runMaxServers - MinServers + 1) servers and 1 to runMaxClients clients,
// in a random configuration (or QPNET_CONF's), with the stress test's checks at the client machines
// unless QPNET_CHECKS=0: porcupine must accept every history, no machine may end, and over the runs
// operations must be answered, some get must find a value, and deployments of 1 or 2 servers (the
// fork's epoch-summary fix) and of more must run.
func TestDeployment(t *testing.T) {
	if testing.Short() {
		t.Skip("deployments of up to 11 processes")
	}
	runs, par := envInt(runsVar, 6), envInt(parVar, 3)
	totals := map[string]int{}
	var mu sync.Mutex
	add := func(k string, v int) {
		mu.Lock()
		totals[k] += v
		mu.Unlock()
	}
	sem := make(chan bool, par)
	var wg sync.WaitGroup
	for i := 0; i < runs; i++ {
		wg.Add(1)
		sem <- true
		go func(i int) {
			defer wg.Done()
			defer func() { <-sem }()
			runDeployment(t, i, MinServers+uint64(i)%(runMaxServers-MinServers+1), 1+rnd(runMaxClients), add)
		}(i)
	}
	wg.Wait()
	t.Logf("over %d runs: %v", runs, totals)
	if totals["answered"] == 0 || totals["found"] == 0 {
		t.Errorf("over %d runs, no operation answered or no get found a value: %v", runs, totals)
	}
	if runs >= 3 && (totals["N<=2"] == 0 || totals["N>2"] == 0) {
		t.Errorf("over %d runs, no deployment of 1 or 2 servers or none of more: %v", runs, totals)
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
			return Out{}
		}
		return Out{Found: true, V: "phantom"}
	}
	for c := range addrs {
		go remote.ServeClient(c, addrs[c], func(int) any { return nil }, phantom, Codec(), attempt(6))
	}
	time.Sleep(200 * time.Millisecond)
	if r := remote.Run(Model(), addrs, Codec(), Gens(6), int(K), attempt(6), 0); r != porcupine.Illegal {
		t.Fatalf("porcupine: %v, want Illegal", r)
	}
}

// Gen's inputs have keys of KeyLen bytes ("key00000", "key00001"); a round's put and get share a
// key; put values are distinct (across clients too), never empty and never NotFound; Gens(nc) gives
// each client its inputs in order.
func TestGen(t *testing.T) {
	seen := map[string]bool{}
	for _, nc := range []uint64{1, 6, 37} {
		g := Gens(nc)
		for c := uint64(0); c < nc; c++ {
			for j := uint64(0); j < K; j++ {
				if g(int(c)).(In) != Gen(c, j) {
					t.Fatalf("Gens(%d)(%d) at %d", nc, c, j)
				}
			}
		}
	}
	for _, c := range []uint64{0, 1, 9, 10, 11, 99, 100, 101, 1000, 49998} {
		for j := uint64(0); j < K; j++ {
			in := Gen(c, j)
			if in.K != "key00000" && in.K != "key00001" {
				t.Errorf("Gen(%d, %d) = %+v: key", c, j, in)
			}
			if in.Put != (j%2 == 0) || (in.Put && (seen[in.V] || in.V == "" || in.V == NotFound)) {
				t.Errorf("Gen(%d, %d) = %+v", c, j, in)
			}
			seen[in.V] = true
			if j%2 == 1 && in.K != Gen(c, j-1).K {
				t.Errorf("Gen(%d, %d) = %+v: not the put's key", c, j, in)
			}
		}
	}
}

// The codec gives back every input and output; bytes that are not an encoding are refused.
func TestCodec(t *testing.T) {
	for _, in := range []In{{}, {Put: true, K: "key00000", V: "v05"}, {K: "\x00\xff", V: "x"}} {
		if x, ok := DecIn(EncIn(in)); !ok || x != in {
			t.Errorf("%+v: %+v %v", in, x, ok)
		}
	}
	for _, o := range []Out{{}, {Unknown: true}, {Found: true, V: "v"}, {Found: true}} {
		if x, ok := DecOut(EncOut(o)); !ok || x != o {
			t.Errorf("%+v: %+v %v", o, x, ok)
		}
	}
	for _, b := range [][]byte{{}, {2}, {0, 1}, append(EncIn(In{K: "a"}), 0)} {
		if _, ok := DecIn(b); ok {
			t.Errorf("DecIn(%v)", b)
		}
	}
	for _, b := range [][]byte{{}, {0}, {2, 0}, {0, 2}} {
		if _, ok := DecOut(b); ok {
			t.Errorf("DecOut(%v)", b)
		}
	}
}

func op(c int, in In, o Out, call, ret int64) porcupine.Operation {
	return porcupine.Operation{ClientId: c, Input: in, Output: o, Call: call, Return: ret}
}

// The model: pending puts take effect at most once, later or never; a get sees the last put to
// take effect.
func TestModel(t *testing.T) {
	p := func(v string) In { return In{Put: true, K: "k", V: v} }
	g := In{K: "k"}
	got := func(v string) Out { return Out{Found: true, V: v} }
	unk := Out{Unknown: true}
	cases := []struct {
		ops []porcupine.Operation
		ok  bool
	}{
		{[]porcupine.Operation{op(0, g, Out{}, 0, 1)}, true},
		{[]porcupine.Operation{op(0, g, got("a"), 0, 1)}, false},
		{[]porcupine.Operation{op(0, p("a"), Out{}, 0, 1), op(1, g, got("a"), 2, 3)}, true},
		{[]porcupine.Operation{op(0, p("a"), Out{}, 0, 1), op(1, g, Out{}, 2, 3)}, false},
		// a pending put seen after a later known put
		{[]porcupine.Operation{op(0, p("a"), unk, 0, 1), op(1, p("b"), Out{}, 2, 3), op(1, g, got("a"), 4, 5)}, true},
		// a pending put takes effect once: a, b, a again is not possible
		{[]porcupine.Operation{op(0, p("a"), unk, 0, 1), op(1, g, got("a"), 2, 3), op(1, p("b"), Out{}, 4, 5),
			op(1, g, got("a"), 6, 7)}, false},
		// a pending put may never take effect
		{[]porcupine.Operation{op(0, p("a"), unk, 0, 1), op(1, g, Out{}, 2, 3)}, true},
		// keys are independent
		{[]porcupine.Operation{op(0, p("a"), Out{}, 0, 1), op(1, In{K: "j"}, Out{}, 2, 3)}, true},
		// a pending put seen after a later known put took effect last: the known put is gone
		{[]porcupine.Operation{op(0, p("a"), unk, 0, 1), op(1, p("b"), Out{}, 2, 3), op(1, g, got("a"), 4, 5),
			op(1, g, got("b"), 6, 7)}, false},
		// a put pending after the known state is still pending when the known state is seen again
		{[]porcupine.Operation{op(1, p("b"), Out{}, 0, 1), op(0, p("a"), unk, 2, 3), op(1, g, got("b"), 4, 5),
			op(1, g, got("a"), 6, 7)}, true},
		// an unknown get changes nothing
		{[]porcupine.Operation{op(0, g, unk, 0, 1), op(1, g, Out{}, 2, 3)}, true},
	}
	for i, c := range cases {
		if porcupine.CheckOperations(Model(), c.ops) != c.ok {
			t.Errorf("case %d: not %v", i, c.ok)
		}
	}
}

// QuePaxa's configuration is the deployment's; every configuration choose can pick crosses the
// wire, and only with the deployment's number of replicas.
func TestConfig(t *testing.T) {
	for _, nm := range [][2]uint64{{3, 1}, {3, 6}, {5, 2}, {12, 3}} {
		d := randomDeployment(nm[0], nm[1], false)
		cfg := config(d)
		if len(cfg.Peers) != len(d.Servers) || len(cfg.Clients) != len(d.Clients) {
			t.Fatalf("config: %+v", cfg)
		}
		for i, p := range cfg.Peers {
			if p.Name != strconv.Itoa(i+1) || p.IP+":"+p.PROXYPORT != d.Servers[i].Proxy ||
				p.IP+":"+p.RECORDERPORT != d.Servers[i].Recorder {
				t.Errorf("peer %d: %+v", i+1, p)
			}
		}
		for c, p := range cfg.Clients {
			if p.Name != strconv.Itoa(int(ClientName)+c) || p.IP+":"+p.CLIENTPORT != d.Clients[c].Client {
				t.Errorf("client %d: %+v", c, p)
			}
		}
	}
	for _, ns := range []uint64{MinServers, 4, 5, MaxServers} {
		seen := map[Conf]bool{}
		for i := 0; i < 20000; i++ {
			c := choose(ns)
			d, ok := decode(c.encode(), ns)
			if !ok || d != c || c.N != ns {
				t.Fatalf("%v: decoded %v, %v", c, d, ok)
			}
			if _, ok := decode(c.encode(), ns+1); ok {
				t.Fatalf("%v decoded for %d replicas", c, ns+1)
			}
			seen[c] = true
		}
		if len(seen) != 2*5*5*8 {
			t.Errorf("choose(%d) picked %d configurations, not all %d", ns, len(seen), 2*5*5*8)
		}
	}
	for _, n := range []uint64{0, 7, 10, 21, 109, 12345} {
		if digits(n) != strconv.FormatUint(n, 10) {
			t.Errorf("digits(%d) = %q", n, digits(n))
		}
	}
}

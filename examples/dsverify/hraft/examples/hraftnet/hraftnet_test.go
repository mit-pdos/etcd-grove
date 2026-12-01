package hraftnet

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
	"github.com/hashicorp/raft/examples/hraftnet/rpctransport"
	"github.com/hashicorp/raft/examples/hraftnet/service"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
)

// A test deployment's machines listen at 10.77.k.1 (examples/lib/robust's machine addresses, k
// from 1 to testHosts: randomDeployment). TestDeployment runs a random deployment's machines in
// this process, in a network namespace of its own whose loopback holds those addresses (a child
// of this test: unshare -rn, which needs user namespaces or root). Each run is a child of its own
// (the servers never stop, and hold their ports), so runs are independent and may run in parallel.
// (The multi-process deployment, one network namespace per machine with the network faults the
// kernel makes, is examples/dsverify/hraftrobust's, over the machines of ./covmachine.)

// The variables a child of TestDeployment reads.
const (
	childVar = "HRAFTNET_CHILD" // "1": this process is a run's child, in its namespace
	runsVar  = "HRAFTNET_RUNS"  // how many runs TestDeployment makes (default 4)
	parVar   = "HRAFTNET_PAR"   // how many runs at once (default 4)
	warmVar  = "HRAFTNET_WARM"  // how long (ms) a run's admin runs before the clients (default 3000)
	opsVar   = "HRAFTNET_OPS"   // the operations per client (default testOps)
)

// testOps is the tests' operations per client: one of the numbers Orch draws (1..MaxOps), small
// so that porcupine's check of the history, run to completion, ends quickly.
const testOps = 8

// testHosts is how many hosts a run's namespace has (10.77.1.1 to 10.77.testHosts.1): at least
// runMaxServers + runMaxClients.
const testHosts = 16

// runMaxClients is the most clients a run of TestDeployment has (the theorem's MaxClients is
// TestWellFormed's).
const runMaxClients = 8

// runMaxServers is the most servers a run of TestDeployment has (raft in one process: the
// theorem's MaxServers is TestWellFormed's).
const runMaxServers = 7

// machineIPs is every test host's address.
func machineIPs() []string {
	var ips []string
	for k := 1; k <= testHosts; k++ {
		ips = append(ips, fmt.Sprintf("10.77.%d.1", k))
	}
	return ips
}

// inNamespace says whether the deployment's addresses can be listened on here.
func inNamespace() bool {
	l, err := net.Listen("tcp", "10.77.1.1:0")
	if err != nil {
		return false
	}
	l.Close()
	return true
}

// runChild runs TestDeploymentRun in a child in a network namespace of its own, with the
// deployment's addresses on its loopback; its output.
func runChild(t *testing.T) (string, error) {
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	script := "ip link set lo up"
	for _, ip := range machineIPs() {
		script += " && ip addr add " + ip + "/32 dev lo"
	}
	script += " && exec \"$0\" \"$@\""
	args := []string{"-rn", "sh", "-c", script, exe, "-test.run=^TestDeploymentRun$", "-test.v", "-test.count=1"}
	if d := os.Getenv("HRAFTNET_COVERPROFILE"); d != "" {
		f, err := os.CreateTemp(d, "cover-*.out")
		if err != nil {
			t.Fatal(err)
		}
		f.Close()
		args = append(args, "-test.coverprofile="+f.Name())
	}
	cmd := exec.Command("unshare", args...)
	cmd.Env = append(os.Environ(), childVar+"=1")
	out, err := cmd.CombinedOutput()
	return string(out), err
}

func envInt(name string, def int) int {
	if v, err := strconv.Atoi(os.Getenv(name)); err == nil && v > 0 {
		return v
	}
	return def
}

// TestDeployment (the non-vacuity test) makes HRAFTNET_RUNS runs of the deployment, each in a
// child (TestDeploymentRun): porcupine must accept every history, and over the runs every kind of
// operation must be answered and every kind of the admin's requests must succeed (the
// configuration chosen, n0 = 3 and 5, both reached), and some read must see two elements or more.
func TestDeployment(t *testing.T) {
	if os.Getenv(childVar) != "" {
		t.Skip("a child runs TestDeploymentRun only")
	}
	if exec.Command("unshare", "-rn", "true").Run() != nil {
		t.Skip("no network namespaces (unshare -rn): run as root or with user namespaces")
	}
	runs, par := envInt(runsVar, 4), envInt(parVar, 4)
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
			out, err := runChild(t)
			mu.Lock()
			defer mu.Unlock()
			if err != nil {
				t.Errorf("run %d: %v\n%s", i, err, out)
				return
			}
			for _, l := range strings.Split(out, "\n") {
				if k := strings.Index(l, "hraftnet-count "); k >= 0 {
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
	for _, k := range []string{"put", "read-log", "read-barrier", "read-verify", "read-list>1", "AddVoter", "AddNonvoter",
		"DemoteVoter", "RemoveServer", "LeadershipTransfer", "Snapshot"} {
		if totals[k] == 0 {
			t.Errorf("no %s answered (succeeded) over %d runs", k, runs)
		}
	}
}

// kind is an operation's kind, for the counts.
func kind(x In) string {
	if x.Put {
		return "put"
	}
	return []string{"read-log", "read-barrier", "read-verify"}[x.Way]
}

// TestDeploymentRun is one run of a random deployment (randomDeployment: 1 to runMaxServers
// servers, 1 to runMaxClients clients), in this process (in a child of TestDeployment): its servers
// (Server(d, i), as the theorem's machines run it) and client machines (Client's, but with a
// client's operations counted by kind), then the orchestrator's steps (Orch's, with the admin's
// successes counted and remote.Run in place of remote.Check, at HRAFTNET_OPS operations per client
// (default testOps: a small number Orch can draw), after the admin has run alone for HRAFTNET_WARM
// ms).
func TestDeploymentRun(t *testing.T) {
	if os.Getenv(childVar) == "" || !inNamespace() {
		t.Skip("run by TestDeployment, in a namespace of its own")
	}
	d := randomDeployment(1+rnd(runMaxServers), 1+rnd(runMaxClients))
	if !WellFormed(d) {
		t.Fatalf("a random deployment is not well formed: %v", d)
	}
	ns, nc := uint64(len(d.Servers)), uint64(len(d.Clients))
	for i := uint64(0); i < ns; i++ {
		go Server(d, i)
	}
	var counts sync.Map
	count := func(k string) {
		v, _ := counts.LoadOrStore(k, new(atomic.Int64))
		v.(*atomic.Int64).Add(1)
	}
	for c := uint64(0); c < nc; c++ {
		go func(c uint64) {
			Register()
			newClient := func(id int) any {
				return &Sys{c: c, conns: serverConns(d), j: 1 + rnd(ns)}
			}
			opc := func(sys any, in any) any {
				x := in.(In)
				o := sys.(*Sys).op(x)
				if !o.Unknown {
					count(kind(x))
					if !x.Put && len(o.V) > ElemLen {
						count("read-list>1")
					}
				}
				return o
			}
			remote.ServeClient(int(c), d.Clients[c], newClient, opc, Codec(), attempt())
		}(c)
	}
	n0 := chooseN0(ns)
	configure(d, n0)
	Register()
	stop := make(chan bool)
	go func() {
		conns := serverConns(d)
		ms := adminMethods()
		for {
			select {
			case <-stop:
				return
			default:
			}
			time.Sleep(time.Duration(rnd(AdminMs)) * time.Millisecond)
			j := adminTarget(conns)
			k := rnd(uint64(len(ms)))
			s := 1 + rnd(ns)
			args := &service.AdminArgs{ID: string(serverID(s)), Addr: string(serverAddr(s))}
			if k == 4 && rnd(2) == 0 {
				args = &service.AdminArgs{ID: "", Addr: ""}
			}
			reply := new(service.AdminReply)
			if conns[j-1].Call(ms[k], args, reply, apiTimeout()) == rpctransport.CallOK && reply.Ok {
				count(strings.TrimPrefix(ms[k], "API."))
			}
		}
	}()
	// the admin alone for a while first (the test's schedule: in the theorem, any)
	time.Sleep(time.Duration(envInt(warmVar, 3000)) * time.Millisecond)
	r := remote.Run(Model(), d.Clients, Codec(), newGen(nc), envInt(opsVar, testOps), attempt(), 0)
	close(stop)
	if r != porcupine.Ok {
		t.Fatalf("porcupine: %v (n0 = %d, deployment %v)", r, n0, d)
	}
	fmt.Printf("hraftnet-count n0=%d 1\n", n0)
	fmt.Printf("hraftnet-count servers=%d 1\n", ns)
	fmt.Printf("hraftnet-count clients=%d 1\n", nc)
	counts.Range(func(k, v any) bool {
		fmt.Printf("hraftnet-count %s %d\n", k, v.(*atomic.Int64).Load())
		return true
	})
}

// controlClients is how many fake client machines the control tests run.
const controlClients = 5

// controlAddrs is controlClients free local addresses, for the control tests' fake client machines.
func controlAddrs(t *testing.T) []string {
	var addrs []string
	for c := uint64(0); c < controlClients; c++ {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		addrs = append(addrs, l.Addr().String())
		l.Close()
	}
	return addrs
}

// controlCaught runs the orchestrator's check up to 20 times, 2 operations a client (porcupine's
// search of a rejected history, with Model's Equal always false, grows fast with its length), each
// time over fresh fake client machines that share one fresh store, mk()'s operation: whether
// porcupine rejected a history.
func controlCaught(t *testing.T, mk func() func(any, any) any) bool {
	for i := 0; i < 20; i++ {
		addrs := controlAddrs(t)
		op := mk()
		for c := range addrs {
			go remote.ServeClient(c, addrs[c], func(int) any { return nil }, op, Codec(), attempt())
		}
		time.Sleep(100 * time.Millisecond)
		if remote.Run(Model(), addrs, Codec(), newGen(controlClients), 2, attempt(), 0) == porcupine.Illegal {
			return true
		}
	}
	return false
}

// fakeStore is a fake client machine's operation over one list shared by all of them: an append
// adds apply(element) to it, a read answers it; with stale, a read answers the list as it was
// after the first append.
func fakeStore(apply func(string) string, stale bool) func() func(any, any) any {
	return func() func(any, any) any {
		var mu sync.Mutex
		var log, first string
		return func(sys any, in any) any {
			x := in.(In)
			mu.Lock()
			defer mu.Unlock()
			if x.Put {
				log += apply(x.V)
				if first == "" {
					first = log
				}
				return Out{}
			}
			if stale {
				return Out{Found: true, V: first}
			}
			return Out{Found: true, V: log}
		}
	}
}

// TestControlStale (a negative control): client machines whose reads return the list as it was
// after the first append, as a server that serves stale reads would, are caught.
func TestControlStale(t *testing.T) {
	if !controlCaught(t, fakeStore(func(v string) string { return v }, true)) {
		t.Fatalf("porcupine accepted every stale history")
	}
}

// TestControlDup (a negative control): client machines whose store applies every append twice, as
// a server that replays a committed command already applied would (a restart's replay after a
// snapshot's restore), are caught.
func TestControlDup(t *testing.T) {
	if !controlCaught(t, fakeStore(func(v string) string { return v + v }, false)) {
		t.Fatalf("porcupine accepted every history with duplicated applies")
	}
}

// TestControlHonest (the controls' own control): client machines whose store applies every append
// once are never caught.
func TestControlHonest(t *testing.T) {
	if controlCaught(t, fakeStore(func(v string) string { return v }, false)) {
		t.Fatalf("porcupine rejected a history of a correct store")
	}
}

// TestModelAppend: Model on hand-made histories (an unknown operation's return is at the end).
func TestModelAppend(t *testing.T) {
	a, b := string(opID(0, 1)), string(opID(1, 1))
	type op struct {
		c         int
		in        In
		out       Out
		call, ret int64
	}
	put := func(c int, v string, unknown bool, call, ret int64) op {
		if unknown {
			ret = 1000
		}
		return op{c, In{Put: true, V: v}, Out{Unknown: unknown}, call, ret}
	}
	read := func(c int, call, ret int64, vs ...string) op {
		return op{c, In{Put: false, Way: WayLog}, Out{Found: true, V: strings.Join(vs, "")}, call, ret}
	}
	cases := []struct {
		name string
		ops  []op
		want porcupine.CheckResult
	}{
		{"applied twice", []op{put(0, a, false, 0, 1), read(1, 2, 3, a, a)}, porcupine.Illegal},
		{"unknown applied twice", []op{put(0, a, true, 0, 0), read(1, 2, 3, a, a)}, porcupine.Illegal},
		{"pending before", []op{put(0, a, true, 0, 0), put(1, b, false, 1, 2), read(2, 3, 4, a, b)}, porcupine.Ok},
		{"pending after", []op{put(0, a, true, 0, 0), put(1, b, false, 1, 2), read(2, 3, 4, b, a)}, porcupine.Ok},
		{"pending not yet", []op{put(0, a, true, 0, 0), put(1, b, false, 1, 2), read(2, 3, 4, b)}, porcupine.Ok},
		{"pending too early", []op{put(0, a, true, 0, 0), put(1, b, false, 1, 2), read(2, 3, 4, b),
			read(3, 5, 6, a, b)}, porcupine.Illegal},
		{"never appended", []op{read(0, 0, 1, a)}, porcupine.Illegal},
		{"real-time order", []op{put(0, a, false, 0, 1), put(1, b, false, 2, 3), read(2, 4, 5, b, a)}, porcupine.Illegal},
		{"in order", []op{put(0, a, false, 0, 1), put(1, b, false, 2, 3), read(2, 4, 5, a, b)}, porcupine.Ok},
		{"concurrent", []op{put(0, a, false, 0, 3), put(1, b, false, 1, 2), read(2, 4, 5, b, a)}, porcupine.Ok},
		{"empty", []op{put(0, a, true, 0, 0), read(1, 1, 2)}, porcupine.Ok},
		{"lost", []op{put(0, a, false, 0, 1), read(1, 2, 3)}, porcupine.Illegal},
		{"not a list", []op{put(0, a, false, 0, 1), op{1, In{Way: WayLog}, Out{Found: true, V: a[:4]}, 2, 3}}, porcupine.Illegal},
	}
	for _, tc := range cases {
		var ops []porcupine.Operation
		for _, o := range tc.ops {
			ops = append(ops, porcupine.Operation{ClientId: o.c, Input: o.in, Call: o.call, Output: o.out, Return: o.ret})
		}
		if got := porcupine.CheckOperations(Model(), ops); got != (tc.want == porcupine.Ok) {
			t.Errorf("%s: porcupine says %v, want %v", tc.name, got, tc.want)
		}
	}
}

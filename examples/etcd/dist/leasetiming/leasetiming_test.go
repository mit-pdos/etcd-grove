package leasetiming

import (
	"fmt"
	"net"
	"os"
	"testing"
	"time"

	"github.com/anishathalye/porcupine"
	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/server"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/walarea"
)

// The non-vacuity test (CLAUDE.md, "Top-level results and trust"): the real cache and writer
// machines (Node) and the orchestrator (RunPrefix) against a real cluster, fault-free, over several
// rounds of fresh random choices on fresh keys. Each round's history must be linearizable and must
// reach: cached reads, writers' writes refused because a cache owned the key, writers' writes
// applied after an owner's lease expired and after an owner's release, and renewals. The TTLs are
// short (testMaxTTL; the members raise them to their minimum, 2 s), and so are the idle waits.
//
// The members are etcd_safe's member program (startCluster).

const (
	testMembers = 3
	testCaches  = 2
	testWriters = 2
	testMaxTTL  = 2
	testOps     = 100
	testRounds  = 3
)

// freeAddrs returns n loopback addresses no listener has now.
func freeAddrs(t *testing.T, n int) []string {
	var as []string
	var ls []net.Listener
	for i := 0; i < n; i++ {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		ls = append(ls, l)
		as = append(as, l.Addr().String())
	}
	for _, l := range ls {
		l.Close()
	}
	return as
}

// clusterConfigs are the configurations of a fresh cluster of k members (etcd_safe's member
// program, server.MainLogger: etcd's full peer handler, so a follower forwards KeepAlive to the
// leader's /leases/internal as in a real deployment), their WAL areas reset. Their names are this
// process's own, so that tests of other processes sharing etcdstart's directories do not collide.
func clusterConfigs(t *testing.T, k int) []server.Config {
	as := freeAddrs(t, 2*k)
	var cl []server.Peer
	var names []string
	for i := 0; i < k; i++ {
		name := fmt.Sprintf("lt%d-%d-%d", os.Getpid(), clusters, i)
		names = append(names, name)
		cl = append(cl, server.Peer{Name: name, Addr: as[2*i]})
	}
	clusters++
	walarea.Reset(t, names...)
	var cs []server.Config
	for i := 0; i < k; i++ {
		cs = append(cs, server.Config{Name: names[i], Peer: as[2*i], Client: as[2*i+1], Cluster: cl,
			Token: "lt-token", SnapCount: etcdstart.NoSnapCount, CatchUp: etcdstart.NoSnapCatchUp})
	}
	return cs
}

// startCluster starts a fresh cluster of k members in this process and returns their client
// endpoints. The members run until the test process exits.
func startCluster(t *testing.T, k int) []string {
	var eps []string
	for _, c := range clusterConfigs(t, k) {
		go server.MainLogger(c, zap.NewNop())
		eps = append(eps, c.Client)
	}
	return eps
}

// clusters counts the clusters this process started (their member names differ).
var clusters int

// awaitLeader waits until a linearizable read through eps answers (the members are electing).
func awaitLeader(t *testing.T, eps []string) {
	cli, err := etcdstart.NewClients(eps, zap.NewNop())
	if err != nil {
		t.Fatal(err)
	}
	defer cli.Close()
	for i := 0; i < 60; i++ {
		c, cancel := ctx()
		_, err := cli.Get(c, "lt-ready")
		cancel()
		if err == nil {
			return
		}
		time.Sleep(500 * time.Millisecond)
	}
	t.Fatal("no leader")
}

// startNodes starts caches cache machines and writers writer machines in this process, clients of
// eps, and returns their addresses (the caches first).
func startNodes(t *testing.T, eps []string, caches int, writers int, maxTTL int64) []string {
	nodes := freeAddrs(t, caches+writers)
	for c, a := range nodes {
		go Node(c, caches, a, eps, maxTTL)
	}
	time.Sleep(time.Second) // the machines listen (the harness's wait, not the program's)
	return nodes
}

// nonVacuous fails the test unless n reached every case.
func nonVacuous(t *testing.T, what string, n Counts) {
	t.Logf("%s: %s", what, n)
	if n.Cached == 0 || n.Refused == 0 || n.AfterExpiry == 0 || n.AfterRelease == 0 || n.Renewals == 0 {
		t.Errorf("%s: a case was never reached: %s", what, n)
	}
}

func TestNonVacuity(t *testing.T) {
	eps := startCluster(t, testMembers)
	awaitLeader(t, eps)
	nodes := startNodes(t, eps, testCaches, testWriters, testMaxTTL)
	for r := 0; r < testRounds; r++ {
		start := time.Now()
		// fresh keys per round (RunPrefix panics if the history is not linearizable)
		h := RunPrefix(fmt.Sprintf("%sr%d/", Prefix, r), nodes, testCaches, testOps, testMaxTTL)
		nonVacuous(t, fmt.Sprintf("round %d (%v)", r, time.Since(start).Round(time.Millisecond)),
			Tally(h, testCaches))
	}
}

// TestGuaranteed checks the deadline arithmetic: margin below the TTL, none for TTLs that bound
// nothing, no overflow at MaxLeaseTTL.
func TestGuaranteed(t *testing.T) {
	t0 := time.Now()
	d, ok := guaranteed(t0, 10)
	if !ok || d.Sub(t0) != 10*time.Second-10*time.Second/1000000*marginPpm {
		t.Errorf("TTL 10: %v %v", d.Sub(t0), ok)
	}
	for _, ttl := range []int64{0, -1, MaxLeaseTTL + 1} {
		if _, ok := guaranteed(t0, ttl); ok {
			t.Errorf("TTL %d bounds something", ttl)
		}
	}
	d, ok = guaranteed(t0, MaxLeaseTTL)
	if !ok || d.Sub(t0) <= 0 {
		t.Errorf("MaxLeaseTTL: %v %v", d.Sub(t0), ok)
	}
	if Attempt(MaxLeaseTTL+1) <= 0 || Attempt(0) <= 0 {
		t.Errorf("Attempt overflows")
	}
}

// TestMargin checks marginPpm against ρ: margin·(1 − ρ) ≥ 2ρ exactly, and it is the least such
// whole number of ppm.
func TestMargin(t *testing.T) {
	const m = 1000000
	if marginPpm*(m-rhoPpm) < 2*rhoPpm*m || (marginPpm-1)*(m-rhoPpm) >= 2*rhoPpm*m {
		t.Errorf("marginPpm %d is not ⌈2ρ/(1−ρ)⌉ at ρ = %d ppm", marginPpm, rhoPpm)
	}
	if marginPpm != 222223 {
		t.Errorf("marginPpm %d, expected 222223", marginPpm)
	}
}

// TestCodec round-trips the machines' calls.
func TestCodec(t *testing.T) {
	cd := Codec()
	in := Input{Kind: KPut, Key: "lt/k1", Val: "v0-7", TTL: MaxLeaseTTL, Wait: 5}
	x, ok := cd.DecIn(cd.EncIn(in))
	if !ok || x.(Input) != in {
		t.Errorf("Input: %v %v", x, ok)
	}
	out := Output{Unknown: false, Ev: EvCached, Val: "v1-2"}
	y, ok := cd.DecOut(cd.EncOut(out))
	if !ok || y.(Output) != out {
		t.Errorf("Output: %v %v", y, ok)
	}
}

// op is a history entry.
func op(c int, call int64, ret int64, in Input, out Output) porcupine.Operation {
	return porcupine.Operation{ClientId: c, Input: in, Call: call, Output: out, Return: ret}
}

// TestModel checks the model on small histories: a stale cached read is rejected; a write of
// unknown outcome may take effect late, once, or never; other keys are independent.
func TestModel(t *testing.T) {
	get := func(k string) Input { return Input{Kind: KGet, Key: k} }
	put := func(k, v string) Input { return Input{Kind: KPut, Key: k, Val: v} }
	applied := Output{Ev: EvApplied}
	unknown := Output{Unknown: true}
	read := func(v string) Output { return Output{Ev: EvRead, Val: v} }
	cached := func(v string) Output { return Output{Ev: EvCached, Val: v} }
	cases := []struct {
		name string
		h    []porcupine.Operation
		ok   bool
	}{
		{"stale cached read", []porcupine.Operation{
			op(0, 1, 2, get("a"), Output{Ev: EvAcquired, Val: ""}),
			op(1, 3, 4, put("a", "x"), applied),
			op(0, 5, 6, get("a"), cached("")),
		}, false},
		{"refused write", []porcupine.Operation{
			op(1, 1, 2, put("a", "x"), Output{Ev: EvRefused}),
			op(0, 3, 4, get("a"), cached("")),
		}, true},
		{"unknown write seen late", []porcupine.Operation{
			op(1, 1, 2, put("a", "x"), unknown),
			op(0, 3, 4, get("a"), read("")),
			op(0, 5, 6, get("a"), read("x")),
		}, true},
		{"unknown write seen twice", []porcupine.Operation{
			op(1, 1, 2, put("a", "x"), unknown),
			op(0, 3, 4, get("a"), read("x")),
			op(1, 5, 6, put("a", "y"), applied),
			op(0, 7, 8, get("a"), read("x")),
		}, false},
		{"keys independent", []porcupine.Operation{
			op(1, 1, 2, put("a", "x"), applied),
			op(0, 3, 4, get("b"), read("")),
			op(0, 5, 6, get("a"), read("x")),
		}, true},
		{"unknown read", []porcupine.Operation{
			op(1, 1, 2, put("a", "x"), applied),
			op(0, 3, 4, get("a"), unknown),
		}, true},
	}
	for _, c := range cases {
		got := porcupine.CheckOperations(Model(), c.h)
		if got != c.ok {
			t.Errorf("%s: linearizable %v, want %v", c.name, got, c.ok)
		}
	}
}

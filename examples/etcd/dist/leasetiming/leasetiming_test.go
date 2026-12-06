package leasetiming

import (
	"fmt"
	"net"
	"os"
	"sync"
	"testing"
	"time"

	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/server"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/walarea"
)

// The non-vacuity test (CLAUDE.md, "Top-level results and trust"): the real workload against a
// real cluster, fault-free, over several rounds of fresh random choices. Each round must reach every
// check: the timing checks on live leases, renewals, leases that expire on their own, and the expiry
// checks on leases seen gone. The TTLs are short (testMaxTTL; the members raise them to their
// minimum, 2 s), so that leases expire while the steps run, without any sleep.
//
//
// The members are etcd_safe's member program (startCluster). Members started with etcdstart serve
// only raft on their peer address, so a follower's forwarded TimeToLive gets a 404, which leasehttp
// reads as "lease not found" (TTL -1): the workload rightly panics there (etcd-grove#90).

const (
	testMembers = 3
	testClients = 3
	testMaxTTL  = 3
	testOps     = 20000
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

// startCluster starts a fresh cluster of k members, each running etcd_safe's member program
// (server.MainLogger: etcd's full peer handler, so a follower forwards TimeToLive and KeepAlive to
// the leader's /leases/internal as in a real deployment), and returns their client endpoints. The
// members run until the test process exits. Their names are this process's own, so that tests of
// other processes sharing etcdstart's directories do not collide.
func startCluster(t *testing.T, k int) []string {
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
	var eps []string
	for i := 0; i < k; i++ {
		c := server.Config{Name: names[i], Peer: as[2*i], Client: as[2*i+1], Cluster: cl,
			Token: "lt-token", SnapCount: etcdstart.NoSnapCount, CatchUp: etcdstart.NoSnapCatchUp}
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

// nonVacuous fails the test unless n reached every check.
func nonVacuous(t *testing.T, what string, n Counts) {
	t.Logf("%s: %s", what, n)
	if n.Grants == 0 || n.Attached == 0 || n.Renewals == 0 || n.LiveChecks == 0 || n.Expired == 0 ||
		n.Revoked == 0 || n.ExpiryChecks == 0 {
		t.Errorf("%s: a check was never reached: %s", what, n)
	}
}

func TestNonVacuity(t *testing.T) {
	eps := startCluster(t, testMembers)
	awaitLeader(t, eps)

	// Work in this process, the clients' runs concurrent, several rounds.
	for r := 0; r < testRounds; r++ {
		var mu sync.Mutex
		var sum Counts
		var wg sync.WaitGroup
		start := time.Now()
		for c := 0; c < testClients; c++ {
			wg.Add(1)
			go func() {
				defer wg.Done()
				cli, err := etcdstart.NewClients(Rotate(eps, c), zap.NewNop())
				if err != nil {
					t.Error(err)
					return
				}
				defer cli.Close()
				// a fresh key space per round: client index r*testClients + c
				n := Work(cli, r*testClients+c, testOps, testMaxTTL)
				mu.Lock()
				sum.Add(n)
				mu.Unlock()
			}()
		}
		wg.Wait()
		nonVacuous(t, fmt.Sprintf("round %d (%v)", r, time.Since(start).Round(time.Millisecond)), sum)
	}

	// The same through the client machines and the orchestrator (Node, Op, Codec, Run).
	nodes := freeAddrs(t, testClients)
	for c, a := range nodes {
		go Node(100+c, a, eps, testOps)
	}
	time.Sleep(time.Second) // the client machines listen (the harness's wait, not the program's)
	sum, answered := Run(nodes, Params{Ops: testOps, MaxTTL: testMaxTTL})
	if answered != testClients {
		t.Errorf("%d of %d client machines answered", answered, testClients)
	}
	nonVacuous(t, "client machines", sum)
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

// TestCodec round-trips the client machines' call.
func TestCodec(t *testing.T) {
	cd := Codec()
	p := Params{Ops: 7, MaxTTL: MaxLeaseTTL}
	in, ok := cd.DecIn(cd.EncIn(p))
	if !ok || in.(Params) != p {
		t.Errorf("Params: %v %v", in, ok)
	}
	n := Counts{1, 2, 3, 4, 5, 6, 7}
	out, ok := cd.DecOut(cd.EncOut(n))
	if !ok || out.(Counts) != n {
		t.Errorf("Counts: %v %v", out, ok)
	}
}

// TestTTLFloor checks the live check's two-clock bound: ⌊left·(1 − ρ)/(1 + ρ)⌋ seconds, never above
// the exact value, no overflow at MaxLeaseTTL.
func TestTTLFloor(t *testing.T) {
	for _, c := range []struct {
		left time.Duration
		want int64
	}{{0, 0}, {-time.Second, 0}, {10 * time.Second, 8}, {1100 * time.Millisecond, 0}, {1300 * time.Millisecond, 1}} {
		if got := ttlFloor(c.left); got != c.want {
			t.Errorf("ttlFloor(%v) = %d, want %d", c.left, got, c.want)
		}
	}
	big := time.Duration(MaxLeaseTTL) * time.Second
	if f := ttlFloor(big); f <= 0 || f > MaxLeaseTTL {
		t.Errorf("ttlFloor(MaxLeaseTTL s) = %d", f)
	}
	// never above the exact bound: f·(1 + ρ)·10⁹ ≤ left·(1 − ρ), in exact integers
	for ms := int64(0); ms < 30000; ms += 7 {
		left := time.Duration(ms) * time.Millisecond
		f := ttlFloor(left)
		if f*1000*(1000000+rhoPpm) > ms*(1000000-rhoPpm) {
			t.Errorf("ttlFloor(%v) = %d exceeds the exact bound", left, f)
		}
	}
}

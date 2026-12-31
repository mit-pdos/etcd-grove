package dist

import (
	"fmt"
	"math"
	"math/rand/v2"
	"os"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/server"
	"github.com/mit-pdos/etcd-grove/examples/lib/authwork"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/robust"
	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/etcdserver/api/membership"
	"go.uber.org/zap"
)

// TestMain runs a member, an orchestrator or a client machine instead of the tests when the test
// started this binary as one (DIST_PROC set: its role, the deployment's file and its index are the
// arguments, RunProcess).
func TestMain(m *testing.M) {
	if os.Getenv("DIST_PROC") != "" {
		if err := RunProcess(os.Args[1:]); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(2)
		}
		os.Exit(0)
	}
	// The machines inherit this process's environment: give them the one the theorems' initial-state assumptions
	// describe (verifyEnvOff: ETCD_VERIFY off; no proxy variable set, so that no non-loopback
	// dial or request goes through a proxy: examples/premisefix/proxyenv).
	for _, k := range []string{"ETCD_VERIFY", "GRPC_BINARY_LOG_FILTER", "HTTP_PROXY", "http_proxy", "HTTPS_PROXY", "https_proxy", "NO_PROXY", "no_proxy"} {
		os.Unsetenv(k)
	}
	os.Exit(m.Run())
}

// testNodes are client machine addresses for the workloads ws, apart from the members' (10.78.j.c+1).
func testNodes(ws []Workload) [][]string {
	nodes := [][]string{}
	for j, w := range ws {
		as := []string{}
		for c := 0; c < deployment.NodeCount(w); c++ {
			as = append(as, fmt.Sprintf("10.78.%d.%d:%d", j, c+1, NodePort))
		}
		nodes = append(nodes, as)
	}
	return nodes
}

// TestWellFormed checks the deployment predicate's Go mirror on random deployments (every machine's
// program's first check passes on them: the deployments TestDist runs are of this kind) and on
// ill-formed ones.
func TestWellFormed(t *testing.T) {
	addr := func(i int) (string, string) {
		return fmt.Sprintf("10.77.%d.1:2380", i+1), fmt.Sprintf("10.77.%d.1:2379", i+1)
	}
	random := func() Deployment {
		ws := RandomWorkloads(ShortSizes)
		d, err := RandomDeployment("wf", 3, addr, ws, testNodes(ws))
		if err != nil {
			t.Fatalf("a random deployment is not well formed: %v: %v", d, err)
		}
		return d
	}
	kinds := map[deployment.Kind]bool{}
	for n := 0; n < 500; n++ {
		d := random()
		for _, w := range d.Workloads {
			kinds[w.Kind] = true
		}
	}
	if len(kinds) != 24 {
		t.Errorf("random deployments covered %d kinds of workload, expected 24", len(kinds))
	}
	d := random()
	bad := d
	bad.Members = append([]Member(nil), d.Members...)
	bad.Members[1].Client = bad.Members[0].Client
	if WellFormed(bad) == nil {
		t.Error("a repeated address passed")
	}
	bad.Members[1].Client = "10.77.2.1:40000"
	if WellFormed(bad) == nil {
		t.Error("an ephemeral port passed")
	}
	// the size bounds (MaxMembers, MaxNameLen, MaxLen)
	bad = d
	bad.Members = append([]Member(nil), d.Members...)
	bad.Members[0].Name = strings.Repeat("n", deployment.MaxNameLen)
	if err := WellFormed(bad); err != nil {
		t.Errorf("a member name of MaxNameLen bytes refused: %v", err)
	}
	bad.Members[0].Name = strings.Repeat("n", deployment.MaxNameLen+1)
	if WellFormed(bad) == nil {
		t.Error("a member name of MaxNameLen+1 bytes passed")
	}
	bad.Members[0].Name = strings.Repeat("n", deployment.MaxLen+1)
	if WellFormed(bad) == nil {
		t.Error("a too-long member name passed")
	}
	bad = d
	bad.Token = strings.Repeat("t", deployment.MaxLen+1)
	if WellFormed(bad) == nil {
		t.Error("a too-long token passed")
	}
	bad = d
	bad.Members = nil
	for i := 0; i <= deployment.MaxMembers; i++ {
		p, c := addr(i)
		bad.Members = append(bad.Members, Member{Name: fmt.Sprintf("m%d", i), Peer: p, Client: c})
	}
	if WellFormed(bad) == nil {
		t.Error("too many members passed")
	}
	// the member names, the token, the server configuration
	bad = d
	bad.Members = append([]Member(nil), d.Members...)
	bad.Members[1].Name = bad.Members[0].Name
	if WellFormed(bad) == nil {
		t.Error("a repeated member name passed")
	}
	bad.Members[1].Name = "m_1"
	if WellFormed(bad) == nil {
		t.Error("a member name with '_' passed")
	}
	bad = d
	bad.Token = ""
	if WellFormed(bad) == nil {
		t.Error("an empty token passed")
	}
	bad = d
	bad.Cfg.SnapCount = 0
	if WellFormed(bad) == nil {
		t.Error("a snapshot count of 0 passed")
	}
	bad = d
	bad.Cfg.CompactorMode, bad.Cfg.Retention = deployment.CompactorPeriodic, 9
	if WellFormed(bad) == nil {
		t.Error("a periodic compactor below its minimum retention passed")
	}
	bad.Cfg.CompactorMode, bad.Cfg.Retention = "hourly", 1000
	if WellFormed(bad) == nil {
		t.Error("an unknown compactor mode passed")
	}
	if deployment.AddrOk("010.1.1.1:80") || deployment.AddrOk("10.1.1:80") || deployment.AddrOk("10.-1.2.3:80") || !deployment.AddrOk("10.77.1.1:2379") {
		t.Error("AddrOk")
	}
	// the member ids raft refuses (IdsOk's RaftIdOk): a deployment with such an id would need a SHA-1
	// preimage, so the check is tested on crafted ids, and the random deployments' ids pass it
	if deployment.RaftIdOk(math.MaxUint64) || deployment.RaftIdOk(math.MaxUint64-1) ||
		!deployment.RaftIdOk(math.MaxUint64-2) || !deployment.RaftIdOk(1) {
		t.Error("RaftIdOk")
	}
	for _, m := range d.Members {
		id := uint64(membership.NewMember(m.Name, types.URLs{{Scheme: "http", Host: m.Peer}}, d.Token, nil).ID)
		if !deployment.RaftIdOk(id) {
			t.Errorf("member %s's id %x refused", m.Name, id)
		}
	}
	// the token provider beside either compactor (the cmp removal's Stage B, 2026-12-06; until then
	// only with the compactor off)
	au := []Workload{{Kind: deployment.Auth}}
	d, err := RandomDeployment("wf", 3, addr, au, testNodes(au))
	if err != nil {
		t.Fatal(err)
	}
	bad = d
	bad.Cfg.CompactorMode, bad.Cfg.Retention = deployment.CompactorRevision, 10
	if err := WellFormed(bad); err != nil {
		t.Errorf("the token provider beside a revision compactor failed: %v", err)
	}
	bad.Cfg.CompactorMode, bad.Cfg.Retention = deployment.CompactorPeriodic, int64(time.Second)
	if err := WellFormed(bad); err != nil {
		t.Errorf("the token provider beside a periodic compactor failed: %v", err)
	}
	// the client machines: their number, their addresses
	kv := []Workload{{Kind: deployment.KV, Clients: 2, Ops: 3}}
	d, err = RandomDeployment("wf", 3, addr, kv, testNodes(kv))
	if err != nil {
		t.Fatal(err)
	}
	bad = d
	bad.Nodes = [][]string{{d.Nodes[0][0]}}
	if WellFormed(bad) == nil {
		t.Error("a missing client machine passed")
	}
	bad.Nodes = [][]string{{d.Nodes[0][0], d.Members[0].Peer}}
	if WellFormed(bad) == nil {
		t.Error("a client machine at a member's address passed")
	}
	bad.Nodes = [][]string{{d.Nodes[0][0], "10.78.0.1"}}
	if WellFormed(bad) == nil {
		t.Error("a client machine address without a port passed")
	}
	bad.Nodes = nil
	if WellFormed(bad) == nil {
		t.Error("no client machine list passed")
	}
	// the workloads' bounds and kinds
	bad = d
	bad.Workloads = []Workload{{Kind: deployment.KV, Clients: 2, Ops: 1 << 59}}
	if WellFormed(bad) == nil {
		t.Error("kv's clients*ops >= 2^60 passed")
	}
	// the workloads' compatibility and their server configuration
	bad = d
	bad.Workloads = []Workload{{Kind: deployment.KV, Clients: 2, Ops: 3}, {Kind: deployment.Durable, Clients: 1}}
	bad.Nodes = [][]string{d.Nodes[0], {}}
	if WellFormed(bad) == nil {
		t.Error("kv beside a workload writing keys passed")
	}
	bad.Workloads = []Workload{{Kind: deployment.Auth}}
	bad.Nodes = [][]string{testNodes(bad.Workloads)[0]}
	bad.Cfg.Auth = false
	if WellFormed(bad) == nil {
		t.Error("auth without the token provider passed")
	}
	bad.Cfg.Auth, bad.Cfg.Retention = true, 0
	if err := WellFormed(bad); err != nil {
		t.Errorf("auth with the token provider failed: %v", err)
	}
	// the token provider only for a workload that needs it (§27.7 Q1)
	bad.Workloads = []Workload{{Kind: deployment.PutGet}}
	bad.Nodes = [][]string{{}}
	bad.Cfg.Auth = true
	if WellFormed(bad) == nil {
		t.Error("the token provider without an auth workload passed")
	}
	bad.Workloads, bad.Nodes = nil, nil
	if WellFormed(bad) == nil {
		t.Error("the token provider without workloads passed")
	}
	bad.Cfg.Auth = false
	if err := WellFormed(bad); err != nil {
		t.Errorf("no workload, no token provider failed: %v", err)
	}
	// A workload that grants leases excludes other key writers (§27.7 Q2).
	// LeaseRead can accompany any grant workload with auth off.
	lws := []Workload{{Kind: deployment.LeaseRead}, {Kind: deployment.LeaseCatchup}}
	bad, err = RandomDeployment("wfl", 3, addr, lws, testNodes(lws))
	if err != nil {
		t.Fatal(err)
	}
	bad.Cfg.Retention = 0
	for _, g := range []deployment.Kind{deployment.LeaseCatchup, deployment.LeaseExpiry, deployment.Locks, deployment.Recipes} {
		for _, x := range []Workload{{Kind: deployment.PutGet}, {Kind: deployment.Compact}, {Kind: deployment.Durable, Clients: 1}} {
			bad.Workloads = []Workload{x, {Kind: g}}
			bad.Nodes = [][]string{{}, {}}
			if WellFormed(bad) == nil {
				t.Errorf("%v beside %v passed", g, x.Kind)
			}
		}
		bad.Workloads = []Workload{{Kind: deployment.LeaseRead}, {Kind: g}}
		bad.Nodes = [][]string{{}, {}}
		if err := WellFormed(bad); err != nil {
			t.Errorf("%v beside leaseRead failed: %v", g, err)
		}
	}
	// A lease can expire while another member catches up. Both grant workloads
	// also run alongside leaseRead, in either order.
	for _, ws := range [][]Workload{
		{{Kind: deployment.LeaseCatchup}, {Kind: deployment.LeaseExpiry}},
		{{Kind: deployment.LeaseExpiry}, {Kind: deployment.LeaseRead}, {Kind: deployment.LeaseCatchup}},
	} {
		bad.Workloads, bad.Nodes = ws, testNodes(ws)
		if err := WellFormed(bad); err != nil {
			t.Errorf("compatible lease workloads %v failed: %v", ws, err)
		}
	}
	// Only Auth, AuthLease and AuthAdmin need the token provider, and each runs alone.
	bad.Cfg.Auth = true
	for _, ws := range [][]Workload{
		{{Kind: deployment.LeaseExpiry}},
		{{Kind: deployment.Locks}},
		{{Kind: deployment.Recipes}},
		{{Kind: deployment.AuthLease}, {Kind: deployment.LeaseExpiry}},
		{{Kind: deployment.AuthAdmin}, {Kind: deployment.PutGet}},
	} {
		bad.Workloads, bad.Nodes = ws, testNodes(ws)
		if WellFormed(bad) == nil {
			t.Errorf("workloads %v with the token provider passed", ws)
		}
	}
	bad.Cfg.Auth = false
	bad.Workloads = []Workload{{Kind: deployment.PutGet}, {Kind: deployment.LeaseRead}}
	bad.Nodes = [][]string{{}, {}}
	if err := WellFormed(bad); err != nil {
		t.Errorf("leaseRead beside putget failed: %v", err)
	}

	maint := Workload{Kind: deployment.Maint, Clients: 2, Ops: 5}
	for _, x := range []Workload{
		{Kind: deployment.KV, Clients: 2, Ops: 3}, {Kind: deployment.Watch, Clients: 1, Ops: 3},
		{Kind: deployment.Cache, Clients: 1, Ops: 3}, {Kind: deployment.Compact},
		{Kind: deployment.PutGet}, {Kind: deployment.Durable, Clients: 1}, {Kind: deployment.LeaseRead},
		{Kind: deployment.LeaseExpiry}, {Kind: deployment.LeaseCatchup}, {Kind: deployment.Locks}, {Kind: deployment.Recipes},
	} {
		ws := []Workload{x, maint}
		if _, err := RandomDeployment("wfm", 3, addr, ws, testNodes(ws)); err != nil {
			t.Errorf("maint beside %v failed: %v", x.Kind, err)
		}
	}
	for _, k := range []deployment.Kind{deployment.Auth, deployment.AuthLease, deployment.AuthAdmin, deployment.Maint} {
		ws := []Workload{{Kind: k}, maint}
		if _, err := RandomDeployment("wfm", 3, addr, ws, testNodes(ws)); err == nil {
			t.Errorf("maint beside %v passed", k)
		}
	}
	// Start from a valid standalone deployment so only the tested field changes.
	ws := []Workload{maint}
	one, err := RandomDeployment("wfm", 3, addr, ws, testNodes(ws))
	if err != nil {
		t.Fatal(err)
	}
	for _, w := range []Workload{
		{Kind: deployment.Maint, Clients: -1}, {Kind: deployment.Maint, Clients: 1 << 31},
		{Kind: deployment.Maint, Ops: -1}, {Kind: deployment.Quota + 1},
	} {
		one.Workloads = []Workload{w}
		if WellFormed(one) == nil {
			t.Errorf("invalid workload %+v passed", w)
		}
	}

	// moveLeader writes no key: it runs beside every workload but the ones that run alone (and itself);
	// the kind after mirror is refused, as are its negative bounds.
	move := Workload{Kind: deployment.MoveLeader, Clients: 1, Ops: 5}
	for _, x := range []Workload{
		{Kind: deployment.KV, Clients: 2, Ops: 3}, {Kind: deployment.Watch, Clients: 1, Ops: 3},
		{Kind: deployment.Cache, Clients: 1, Ops: 3}, {Kind: deployment.Compact},
		{Kind: deployment.PutGet}, {Kind: deployment.Durable, Clients: 1}, {Kind: deployment.LeaseRead},
		{Kind: deployment.LeaseExpiry}, {Kind: deployment.LeaseCatchup}, {Kind: deployment.Mirror}, maint,
	} {
		ws := []Workload{x, move}
		if _, err := RandomDeployment("wfl", 3, addr, ws, testNodes(ws)); err != nil {
			t.Errorf("moveLeader beside %v failed: %v", x.Kind, err)
		}
	}
	for _, k := range []deployment.Kind{deployment.Auth, deployment.AuthLease, deployment.MoveLeader} {
		ws := []Workload{{Kind: k}, move}
		if _, err := RandomDeployment("wfl", 3, addr, ws, testNodes(ws)); err == nil {
			t.Errorf("moveLeader beside %v passed", k)
		}
	}
	for _, w := range []Workload{
		{Kind: deployment.MoveLeader, Clients: -1}, {Kind: deployment.MoveLeader, Ops: -1},
	} {
		one.Workloads = []Workload{w}
		if WellFormed(one) == nil {
			t.Errorf("invalid workload %+v passed", w)
		}
	}

	// health writes no key and asks every member: it runs beside every workload but the ones that run
	// alone (and itself), where every member serves its health endpoints
	health := Workload{Kind: deployment.Health, Clients: 1, Ops: 5}
	for _, x := range []Workload{
		{Kind: deployment.KV, Clients: 2, Ops: 3}, {Kind: deployment.LeaseCatchup}, maint, move,
	} {
		ws := []Workload{x, health}
		d, err := RandomDeployment("wfh", 3, addr, ws, testNodes(ws))
		if err != nil {
			t.Errorf("health beside %v failed: %v", x.Kind, err)
			continue
		}
		ms := d.Members
		d.Members = append([]Member(nil), ms...)
		d.Members[1].Health = ""
		if WellFormed(d) == nil {
			t.Error("health with a member serving no health endpoint passed")
		}
		d.Workloads, d.Nodes = d.Workloads[:1], d.Nodes[:1]
		if err := WellFormed(d); err != nil {
			t.Errorf("a member serving no health endpoint, without the health workload, failed: %v", err)
		}
		d.Members[1].Health = d.Members[0].Client
		if WellFormed(d) == nil {
			t.Error("a health address that is another member's client address passed")
		}
	}
	for _, k := range []deployment.Kind{deployment.Auth, deployment.AuthLease, deployment.AuthAdmin, deployment.Health} {
		ws := []Workload{{Kind: k}, health}
		if _, err := RandomDeployment("wfh", 3, addr, ws, testNodes(ws)); err == nil {
			t.Errorf("health beside %v passed", k)
		}
	}
	for _, w := range []Workload{
		{Kind: deployment.Health, Clients: -1}, {Kind: deployment.Health, Ops: -1},
	} {
		one.Workloads = []Workload{w}
		if WellFormed(one) == nil {
			t.Errorf("invalid workload %+v passed", w)
		}
	}
	if deployment.Health.String() != "health" {
		t.Error("health's name")
	}
	if deployment.MoveLeader.String() != "moveLeader" || deployment.Naming.String() != "naming" {
		t.Error("moveLeader's or naming's name")
	}
	// naming writes keys of its own: beside the other workloads that do, not beside one that needs a sole
	// writer or grants leases
	naming := Workload{Kind: deployment.Naming}
	for _, x := range []Workload{{Kind: deployment.Compact}, {Kind: deployment.PutGet},
		{Kind: deployment.Durable, Clients: 1}, {Kind: deployment.LeaseRead}, {Kind: deployment.Mirror}, maint, move} {
		ws := []Workload{x, naming}
		if _, err := RandomDeployment("wfn", 3, addr, ws, testNodes(ws)); err != nil {
			t.Errorf("naming beside %v failed: %v", x.Kind, err)
		}
	}
	for _, x := range []Workload{{Kind: deployment.KV, Clients: 2, Ops: 3}, {Kind: deployment.Watch, Clients: 1, Ops: 3},
		{Kind: deployment.Cache, Clients: 1, Ops: 3}, {Kind: deployment.Auth}, {Kind: deployment.LeaseExpiry}, naming} {
		ws := []Workload{x, naming}
		if _, err := RandomDeployment("wfn", 3, addr, ws, testNodes(ws)); err == nil {
			t.Errorf("naming beside %v passed", x.Kind)
		}
	}

	// downgrade, as moveLeader.
	down := Workload{Kind: deployment.Downgrade, Ops: 5}
	for _, x := range []Workload{
		{Kind: deployment.KV, Clients: 2, Ops: 3}, {Kind: deployment.Watch, Clients: 1, Ops: 3},
		{Kind: deployment.Cache, Clients: 1, Ops: 3}, {Kind: deployment.Compact},
		{Kind: deployment.PutGet}, {Kind: deployment.Durable, Clients: 1}, {Kind: deployment.LeaseRead},
		{Kind: deployment.LeaseExpiry}, {Kind: deployment.LeaseCatchup}, maint, move,
		{Kind: deployment.Locks}, {Kind: deployment.Recipes}, {Kind: deployment.STM, Clients: 1, Ops: 3},
		{Kind: deployment.Leasing, Clients: 1, Ops: 3}, {Kind: deployment.Kube}, {Kind: deployment.Quota},
	} {
		ws := []Workload{x, down}
		if _, err := RandomDeployment("wfd", 3, addr, ws, testNodes(ws)); err != nil {
			t.Errorf("downgrade beside %v failed: %v", x.Kind, err)
		}
	}
	for _, k := range []deployment.Kind{deployment.Auth, deployment.AuthLease, deployment.AuthAdmin, deployment.Downgrade} {
		ws := []Workload{{Kind: k}, down}
		if _, err := RandomDeployment("wfd", 3, addr, ws, testNodes(ws)); err == nil {
			t.Errorf("downgrade beside %v passed", k)
		}
	}
	for _, w := range []Workload{{Kind: deployment.Quota + 1}, {Kind: deployment.Downgrade, Ops: -1}} {
		one.Workloads = []Workload{w}
		if WellFormed(one) == nil {
			t.Errorf("invalid workload %+v passed", w)
		}
	}
	if deployment.Downgrade.String() != "downgrade" || deployment.Recipes.String() != "recipes" {
		t.Error("downgrade's name")
	}
}

// TestWellFormedMirror: the mirror workload writes keys, but reads no revision as its own: it runs
// beside compact, putget and durable, and beside no workload that needs the only writer or grants leases.
func TestWellFormedMirror(t *testing.T) {
	addr := func(i int) (string, string) {
		return fmt.Sprintf("127.0.0.1:%d", 20000+2*i), fmt.Sprintf("127.0.0.1:%d", 20001+2*i)
	}
	m := Workload{Kind: deployment.Mirror}
	for _, c := range []struct {
		w  Workload
		ok bool
	}{
		{Workload{Kind: deployment.Compact}, true}, {Workload{Kind: deployment.PutGet}, true},
		{Workload{Kind: deployment.Durable, Clients: 1}, true}, {Workload{Kind: deployment.LeaseRead}, true},
		{Workload{Kind: deployment.KV, Clients: 2, Ops: 3}, false}, {Workload{Kind: deployment.Watch, Clients: 1, Ops: 3}, false},
		{Workload{Kind: deployment.Cache, Clients: 1, Ops: 3}, false}, {Workload{Kind: deployment.LeaseCatchup}, false},
		{Workload{Kind: deployment.LeaseExpiry}, false}, {Workload{Kind: deployment.Auth}, false}, {m, false},
	} {
		ws := []Workload{c.w, m}
		if _, err := RandomDeployment("wfi", 3, addr, ws, testNodes(ws)); (err == nil) != c.ok {
			t.Errorf("mirror beside %v: %v", c.w.Kind, err)
		}
	}
	if m.Kind.String() != "mirror" {
		t.Error("mirror's name")
	}
}

// TestWellFormedSTM: the stm workload writes keys, but reads no revision as its own: it runs beside compact,
// putget, durable, mirror, naming and the workloads that write no key, and beside no workload that needs the
// only writer, grants leases or runs alone; its bounds are maint's.
func TestWellFormedSTM(t *testing.T) {
	addr := func(i int) (string, string) {
		return fmt.Sprintf("127.0.0.1:%d", 20000+2*i), fmt.Sprintf("127.0.0.1:%d", 20001+2*i)
	}
	m := Workload{Kind: deployment.STM, Clients: 2, Ops: 5}
	for _, c := range []struct {
		w  Workload
		ok bool
	}{
		{Workload{Kind: deployment.Compact}, true}, {Workload{Kind: deployment.PutGet}, true},
		{Workload{Kind: deployment.Durable, Clients: 1}, true}, {Workload{Kind: deployment.Mirror}, true},
		{Workload{Kind: deployment.Naming}, true}, {Workload{Kind: deployment.LeaseRead}, true},
		{Workload{Kind: deployment.Maint, Clients: 1, Ops: 3}, true},
		{Workload{Kind: deployment.KV, Clients: 2, Ops: 3}, false}, {Workload{Kind: deployment.Watch, Clients: 1, Ops: 3}, false},
		{Workload{Kind: deployment.Cache, Clients: 1, Ops: 3}, false}, {Workload{Kind: deployment.LeaseExpiry}, false},
		{Workload{Kind: deployment.Locks}, false}, {Workload{Kind: deployment.Recipes}, false},
		{Workload{Kind: deployment.Leasing, Clients: 1, Ops: 3}, false},
		{Workload{Kind: deployment.Auth}, false}, {m, false},
	} {
		ws := []Workload{c.w, m}
		if _, err := RandomDeployment("wfs", 3, addr, ws, testNodes(ws)); (err == nil) != c.ok {
			t.Errorf("stm beside %v: %v", c.w.Kind, err)
		}
	}
	for _, w := range []Workload{{Kind: deployment.STM, Clients: -1}, {Kind: deployment.STM, Clients: 1 << 31},
		{Kind: deployment.STM, Ops: -1}, {Kind: deployment.Quota + 1}, {Kind: deployment.Kind(100)}} {
		ws := []Workload{w}
		if _, err := RandomDeployment("wfs", 3, addr, ws, testNodes(ws)); err == nil {
			t.Errorf("invalid workload %+v passed", w)
		}
	}
	if m.Kind.String() != "stm" {
		t.Error("stm's name")
	}
}

// TestWellFormedLeasing: the leasing workload writes keys and grants leases: it runs beside the workloads
// that write no key and grant none, and beside no other.
func TestWellFormedLeasing(t *testing.T) {
	addr := func(i int) (string, string) {
		return fmt.Sprintf("127.0.0.1:%d", 20000+2*i), fmt.Sprintf("127.0.0.1:%d", 20001+2*i)
	}
	m := Workload{Kind: deployment.Leasing, Clients: 2, Ops: 3}
	for _, c := range []struct {
		w  Workload
		ok bool
	}{
		{Workload{Kind: deployment.LeaseRead}, true}, {Workload{Kind: deployment.Maint, Clients: 1, Ops: 1}, true},
		{Workload{Kind: deployment.MoveLeader, Clients: 1, Ops: 1}, true}, {Workload{Kind: deployment.Health, Clients: 1, Ops: 1}, true},
		{Workload{Kind: deployment.KV, Clients: 2, Ops: 3}, false}, {Workload{Kind: deployment.PutGet}, false},
		{Workload{Kind: deployment.Naming}, false}, {Workload{Kind: deployment.LeaseCatchup}, false},
		{Workload{Kind: deployment.Locks}, false}, {Workload{Kind: deployment.Recipes}, false},
		{Workload{Kind: deployment.STM, Clients: 1, Ops: 3}, false},
		{Workload{Kind: deployment.LeaseExpiry}, false}, {Workload{Kind: deployment.Auth}, false}, {m, false},
	} {
		ws := []Workload{c.w, m}
		if _, err := RandomDeployment("wfg", 3, addr, ws, testNodes(ws)); (err == nil) != c.ok {
			t.Errorf("leasing beside %v: %v", c.w.Kind, err)
		}
	}
	ws := []Workload{m}
	d, err := RandomDeployment("wfg", 3, addr, ws, testNodes(ws))
	if err != nil {
		t.Fatal(err)
	}
	for _, w := range []Workload{{Kind: deployment.Leasing, Clients: -1}, {Kind: deployment.Leasing, Ops: -1}, {Kind: deployment.Kind(100)}} {
		d.Workloads = []Workload{w}
		if WellFormed(d) == nil {
			t.Errorf("invalid workload %+v passed", w)
		}
	}
	if deployment.Leasing.String() != "leasing" || deployment.Kind(100).String() != "unknown" {
		t.Error("leasing's name")
	}
}

// TestWellFormedKube: the kube workload writes keys (under a prefix of its own), needs no sole writer, grants no
// lease and needs no auth: beside every other kind, it runs exactly where one of these rules does not refuse it.
func TestWellFormedKube(t *testing.T) {
	addr := func(i int) (string, string) {
		return fmt.Sprintf("127.0.0.1:%d", 20000+2*i), fmt.Sprintf("127.0.0.1:%d", 20001+2*i)
	}
	kube := Workload{Kind: deployment.Kube}
	n := 0
	for _, c := range []struct {
		w  Workload
		ok bool
	}{
		// they write keys elsewhere, and rely on no revision being their own
		{Workload{Kind: deployment.Compact}, true}, {Workload{Kind: deployment.PutGet}, true},
		{Workload{Kind: deployment.Durable, Clients: 1}, true}, {Workload{Kind: deployment.Naming}, true},
		{Workload{Kind: deployment.Mirror}, true}, {Workload{Kind: deployment.STM, Clients: 2, Ops: 5}, true},
		// they write no key
		{Workload{Kind: deployment.LeaseRead}, true}, {Workload{Kind: deployment.Maint, Clients: 1, Ops: 3}, true},
		{Workload{Kind: deployment.MoveLeader, Clients: 1, Ops: 3}, true}, {Workload{Kind: deployment.Health, Clients: 1, Ops: 3}, true},
		{Workload{Kind: deployment.Downgrade, Ops: 3}, true},
		// they need the only writer
		{Workload{Kind: deployment.Quota}, false},
		{Workload{Kind: deployment.KV, Clients: 2, Ops: 3}, false}, {Workload{Kind: deployment.Watch, Clients: 1, Ops: 3}, false},
		{Workload{Kind: deployment.Cache, Clients: 1, Ops: 3}, false},
		// they grant leases
		{Workload{Kind: deployment.LeaseCatchup}, false}, {Workload{Kind: deployment.LeaseExpiry}, false},
		{Workload{Kind: deployment.Locks}, false}, {Workload{Kind: deployment.Recipes}, false},
		{Workload{Kind: deployment.Leasing, Clients: 1, Ops: 3}, false},
		// they run alone, with auth on
		{Workload{Kind: deployment.Auth}, false}, {Workload{Kind: deployment.AuthLease}, false},
		{Workload{Kind: deployment.AuthAdmin}, false},
		{kube, false},
	} {
		n++
		for _, ws := range [][]Workload{{c.w, kube}, {kube, c.w}} {
			if _, err := RandomDeployment("wfk", 3, addr, ws, testNodes(ws)); (err == nil) != c.ok {
				t.Errorf("kube beside %v: %v", c.w.Kind, err)
			}
		}
	}
	named := 0
	for k := deployment.Kind(0); k <= deployment.Quota; k++ {
		if k.String() != "unknown" {
			named++
		}
	}
	if n != named {
		t.Errorf("%d kinds tried beside kube, %d exist", n, named)
	}
	ws := []Workload{{Kind: deployment.Quota + 1}}
	if _, err := RandomDeployment("wfk", 3, addr, ws, testNodes(ws)); err == nil {
		t.Error("the kind after quota's passed")
	}
	if deployment.Kube.String() != "kube" || (deployment.Quota+1).String() != "unknown" {
		t.Error("kube's name")
	}
}

// TestWellFormedQuota: the quota workload runs beside no workload that writes keys or grants leases, and
// exactly the deployments with it have a quota of their own.
func TestWellFormedQuota(t *testing.T) {
	addr := func(i int) (string, string) {
		return fmt.Sprintf("127.0.0.1:%d", 20000+2*i), fmt.Sprintf("127.0.0.1:%d", 20001+2*i)
	}
	q := Workload{Kind: deployment.Quota}
	for _, c := range []struct {
		w  Workload
		ok bool
	}{
		{Workload{Kind: deployment.LeaseRead}, true}, {Workload{Kind: deployment.Maint, Clients: 1, Ops: 1}, true},
		{Workload{Kind: deployment.MoveLeader, Clients: 1, Ops: 1}, true}, {Workload{Kind: deployment.Health, Clients: 1, Ops: 1}, true},
		{Workload{Kind: deployment.PutGet}, false}, {Workload{Kind: deployment.Kube}, false},
		{Workload{Kind: deployment.STM, Clients: 1, Ops: 3}, false}, {Workload{Kind: deployment.KV, Clients: 2, Ops: 3}, false},
		{Workload{Kind: deployment.Locks}, false}, {Workload{Kind: deployment.Recipes}, false},
		{Workload{Kind: deployment.Leasing, Clients: 1, Ops: 3}, false}, {Workload{Kind: deployment.LeaseCatchup}, false},
		{Workload{Kind: deployment.LeaseExpiry}, false}, {Workload{Kind: deployment.Auth}, false}, {q, false},
	} {
		ws := []Workload{c.w, q}
		if _, err := RandomDeployment("wfq", 3, addr, ws, testNodes(ws)); (err == nil) != c.ok {
			t.Errorf("quota beside %v: %v", c.w.Kind, err)
		}
	}
	d, err := RandomDeployment("wfq", 3, addr, []Workload{q}, [][]string{{}})
	if err != nil {
		t.Fatal(err)
	}
	for _, c := range []struct {
		ws    []Workload
		quota int64
		ok    bool
	}{
		{[]Workload{q}, 1 << 20, true}, {[]Workload{q}, deployment.MaxQuota, true}, {[]Workload{q}, 0, false},
		{[]Workload{q}, -1, false}, {[]Workload{q}, deployment.MaxQuota + 1, false},
		{[]Workload{{Kind: deployment.PutGet}}, 1 << 20, false}, {[]Workload{{Kind: deployment.PutGet}}, 0, true},
	} {
		d.Workloads, d.Cfg.Quota = c.ws, c.quota
		if err := WellFormed(d); (err == nil) != c.ok {
			t.Errorf("quota %d, workloads %v: %v", c.quota, c.ws, err)
		}
	}
}

// TestWellFormedMaxMembers: a deployment of deployment.MaxMembers members passes WellFormed (their
// peer ports chosen so that the member ids' 16 and 15 low bits are distinct and nonzero, condition 3:
// an id hashes the peer URLs and the token, not the name),
// and the path a member's machine takes from it runs at that size: ConfigOf of every member, its
// initial cluster as etcd's URLsMap, the "name=http://peer,..." string bootstrap joins and parses
// back, and etcd's cluster built from it (membership.NewClusterFromURLsMap), every id distinct.
func TestWellFormedMaxMembers(t *testing.T) {
	ws := RandomWorkloads(ShortSizes)
	small, err := RandomDeployment("max", 3, func(i int) (string, string) {
		return fmt.Sprintf("10.77.%d.1:2380", i+1), fmt.Sprintf("10.77.%d.1:2379", i+1)
	}, ws, testNodes(ws))
	if err != nil {
		t.Fatalf("a random deployment is not well formed: %v", err)
	}
	d := small
	d.Members = nil
	low16, low15 := map[uint64]bool{}, map[uint64]bool{}
	for i := 0; i < deployment.MaxMembers; i++ {
		host := fmt.Sprintf("10.%d.%d.1", 1+i/250, 1+i%250)
		c, name := host+":2379", fmt.Sprintf("m%d", i)
		found := false
		for k := 0; k < 1000 && !found; k++ {
			p := fmt.Sprintf("%s:%d", host, 3000+k)
			id := uint64(membership.NewMember(name, types.URLs{{Scheme: "http", Host: p}}, d.Token, nil).ID)
			a, b := id&0xffff, id&0x7fff
			if a == 0 || !deployment.RaftIdOk(id) || low16[a] || low15[b] {
				continue
			}
			low16[a], low15[b] = true, true
			d.Members = append(d.Members, Member{Name: name, Peer: p, Client: c, Health: host + ":2378"})
			found = true
		}
		if !found {
			t.Fatalf("no name for member %d", i)
		}
	}
	if err := WellFormed(d); err != nil {
		t.Fatalf("a deployment of MaxMembers members refused: %v", err)
	}
	for i := range d.Members {
		c := server.ConfigOf(d, i)
		if c.Name != d.Members[i].Name || len(c.Cluster) != deployment.MaxMembers {
			t.Fatalf("ConfigOf(d, %d): name %q, %d peers", i, c.Name, len(c.Cluster))
		}
	}
	c := server.ConfigOf(d, 0)
	um := types.URLsMap{}
	for _, p := range c.Cluster {
		um[p.Name] = types.URLs{{Scheme: "http", Host: p.Addr}}
	}
	s := um.String()
	back, err := types.NewURLsMap(s)
	if err != nil || len(back) != deployment.MaxMembers || back.String() != s {
		t.Fatalf("the initial cluster (%d bytes) does not round-trip: %v", len(s), err)
	}
	cl, err := membership.NewClusterFromURLsMap(zap.NewNop(), d.Token, back)
	if err != nil {
		t.Fatalf("NewClusterFromURLsMap: %v", err)
	}
	if n := len(cl.MemberIDs()); n != deployment.MaxMembers {
		t.Fatalf("the cluster has %d member ids, not %d", n, deployment.MaxMembers)
	}
	t.Logf("%d members, initial cluster %d bytes", len(d.Members), len(s))
}

// bootOnlyReached runs server.MainBootOnly(d, i) for every member i of d and says, per member, whether it
// reached etcd's NewServer: whether the member's data directory and WAL exist afterwards (NewServer creates
// them; every check before it returns without touching the disk). The directories are removed.
func bootOnlyReached(t *testing.T, d Deployment) []bool {
	var got []bool
	for i, m := range d.Members {
		dir := etcdstart.DataBase + "/" + m.Name + ".etcd"
		wal := etcdstart.WALBase + "/" + m.Name + ".etcd"
		os.RemoveAll(dir)
		os.RemoveAll(wal)
		server.MainBootOnly(d, i)
		_, errD := os.Stat(dir)
		_, errW := os.Stat(wal + "/wal")
		got = append(got, errD == nil && errW == nil)
		os.RemoveAll(dir)
		os.RemoveAll(wal)
	}
	return got
}

// TestMainBootOnly: the boot-only program's checks (non-vacuity of etcd_bootonly_robust, which has no premise
// on the deployment). A well-formed deployment of the boot-only class (auth off, Retention 0, no workload that
// grants leases: here a KV workload, and no workload) passes them and every member reaches NewServer; a
// well-formed deployment outside the class (auth on, an auto-compactor, a lease-granting workload) and a
// malformed one return before it.
func TestMainBootOnly(t *testing.T) {
	addr := func(i int) (string, string) {
		return fmt.Sprintf("10.77.%d.1:2380", i+1), fmt.Sprintf("10.77.%d.1:2379", i+1)
	}
	tag := "bootonly" + strconv.FormatInt(time.Now().UnixNano()%1000000, 10)
	mk := func(t *testing.T, sfx string, ws []Workload, cfg ServerCfg) Deployment {
		d, err := RandomDeployment(tag+sfx, 3, addr, ws, testNodes(ws))
		d.Cfg = cfg
		if err = WellFormed(d); err != nil {
			t.Fatalf("not well formed: %v: %v", d, err)
		}
		return d
	}
	all := func(bs []bool, want bool) bool {
		for _, b := range bs {
			if b != want {
				return false
			}
		}
		return len(bs) > 0
	}
	in := ServerCfg{SnapCount: 100, CatchUp: 5}
	for _, c := range []struct {
		name string
		ws   []Workload
	}{
		{"kv", []Workload{{Kind: deployment.KV, Clients: 2, Ops: 3}}},
		{"none", nil},
		{"putget+leaseRead", []Workload{{Kind: deployment.PutGet}, {Kind: deployment.LeaseRead}}},
		{"watch+maint", []Workload{{Kind: deployment.Watch, Clients: 1, Ops: 3}, {Kind: deployment.Maint, Clients: 2, Ops: 5}}},
	} {
		t.Run("in/"+c.name, func(t *testing.T) {
			d := mk(t, "i"+strconv.Itoa(len(c.ws)), c.ws, in)
			if got := bootOnlyReached(t, d); !all(got, true) {
				t.Fatalf("a deployment of the class did not reach NewServer at every member: %v", got)
			}
		})
	}
	out := []struct {
		name string
		ws   []Workload
		cfg  ServerCfg
	}{
		{"auth", []Workload{{Kind: deployment.Auth}}, ServerCfg{SnapCount: 100, CatchUp: 5, Auth: true}},
		{"authLease", []Workload{{Kind: deployment.AuthLease}}, ServerCfg{SnapCount: 100, CatchUp: 5, Auth: true}},
		{"authAdmin", []Workload{{Kind: deployment.AuthAdmin}}, ServerCfg{SnapCount: 100, CatchUp: 5, Auth: true}},
		{"retention", []Workload{{Kind: deployment.KV, Clients: 2, Ops: 3}},
			ServerCfg{CompactorMode: deployment.CompactorRevision, Retention: 10, SnapCount: 100, CatchUp: 5}},
		{"leaseCatchup", []Workload{{Kind: deployment.LeaseCatchup}}, in},
		{"leaseExpiry", []Workload{{Kind: deployment.LeaseExpiry}}, in},
		{"locks", []Workload{{Kind: deployment.Locks}}, in},
		{"recipes", []Workload{{Kind: deployment.Recipes}}, in},
		{"leasing", []Workload{{Kind: deployment.Leasing, Clients: 1, Ops: 1}}, in},
	}
	for k, c := range out {
		t.Run("out/"+c.name, func(t *testing.T) {
			d := mk(t, "o"+strconv.Itoa(k), c.ws, c.cfg)
			if got := bootOnlyReached(t, d); !all(got, false) {
				t.Fatalf("a deployment outside the class reached NewServer: %v", got)
			}
		})
	}
	t.Run("malformed", func(t *testing.T) {
		d := mk(t, "m", nil, in)
		d.Cfg.SnapCount = 0
		if got := bootOnlyReached(t, d); !all(got, false) {
			t.Fatalf("a malformed deployment reached NewServer: %v", got)
		}
	})
}

// TestNodeCount checks that the auth workload's client machines are its principals.
func TestNodeCount(t *testing.T) {
	if deployment.NodeCount(Workload{Kind: deployment.Auth}) != len(authwork.Principals()) {
		t.Error("deployment.AuthPrincipals is not len(authwork.Principals())")
	}
}

// TestNode checks Deployment.Node against Lean's nodeList: the client machines in the workloads'
// order, then by index.
func TestNode(t *testing.T) {
	d := Deployment{Workloads: []Workload{{Kind: deployment.KV, Clients: 2}, {Kind: deployment.Compact},
		{Kind: deployment.Watch, Clients: 1}}, Nodes: [][]string{{"a", "b"}, {}, {"c"}}}
	want := []string{"a", "b", "c"}
	for n := -1; n <= len(want); n++ {
		j, c, ok := d.Node(n)
		if ok != (0 <= n && n < len(want)) || ok && d.Nodes[j][c] != want[n] {
			t.Errorf("Node(%d) = %d, %d, %v", n, j, c, ok)
		}
	}
}

// wanted says whether the workloads ws have one of a kind DIST_WANT names (comma-separated kind
// names, e.g. auth,authLease), or DIST_WANT is unset: to aim the random deployments at some
// workloads.
func wanted(ws []Workload) bool {
	want := os.Getenv("DIST_WANT")
	if want == "" {
		return true
	}
	for _, w := range ws {
		for _, k := range strings.Split(want, ",") {
			if w.Kind.String() == k {
				return true
			}
		}
	}
	return false
}

// deployRound runs one random deployment of k members: its network, its cluster, its clients
// under the faults; it fails t on a failure.
func deployRound(t *testing.T, round int, netns bool, crash string, sz Sizes, deadline time.Duration) []string {
	return deployRoundOf(t, round, netns, crash, sz, nil, deadline)
}

// deployRoundOf is deployRound with the workloads fixed (fixed, if not nil, instead of random ones);
// it returns the workloads' result lines (nil if the round failed).
func deployRoundOf(t *testing.T, round int, netns bool, crash string, sz Sizes, fixed []Workload, deadline time.Duration) []string {
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	n, err := robust.NewNetworkOrLocal(netns, "ed")
	if err != nil {
		t.Fatal(err)
	}
	defer n.Close()
	ms, addr, err := MemberMachines(n, 3, 20000+2*rand.IntN(5000))
	if err != nil {
		t.Fatal(err)
	}
	if s := os.Getenv("DIST_OPS"); s != "" {
		if n, err := strconv.Atoi(s); err == nil && n > 0 {
			sz.KVOps, sz.WriterOps, sz.CacheOps = n, n, n
		}
	}
	ws := fixed
	for tries := 0; fixed == nil && (ws == nil || !wanted(ws)) && tries < 1000; tries++ {
		ws = RandomWorkloads(sz)
	}
	nms, nodes, err := NodeMachines(n, ws)
	if err != nil {
		t.Fatal(err)
	}
	tag := fmt.Sprintf("d%d-%d", os.Getpid(), round)
	d, err := RandomDeployment(tag, 3, addr, ws, nodes)
	if err != nil {
		t.Fatalf("%v: %v", d, err)
	}
	cfg := robust.Config{Crash: crash, CrashPause: 2 * time.Second, Downtime: time.Second, Netns: netns,
		NetPause: time.Second, NetHold: 2 * time.Second, Deadline: deadline,
		FaultsAtStart: os.Getenv("DIST_FAULTS") == "start", SetupWait: 3 * time.Minute}
	work, err := os.MkdirTemp("", "etcddist-")
	if err != nil {
		t.Fatal(err)
	}
	start := time.Now()
	r, err := robust.NewRun(cfg, robust.Command{Path: exe, Env: []string{"DIST_PROC=1"}}, n, work)
	if err != nil {
		t.Fatal(err)
	}
	c, err := Start(d, r, n, ms, nms)
	if err != nil {
		r.Stop()
		os.RemoveAll(work)
		t.Fatalf("%v: %v", d, err)
	}
	res := c.Run()
	r.Stop()
	c.Stop()
	t.Logf("round %d: %v (%v)\n  %s; network: %s\n  %s", round, d, time.Since(start).Round(time.Second),
		&r.Stats, r.NetStats(), strings.Join(res.Lines, "\n  "))
	if res.Err != nil {
		t.Errorf("round %d: %v (work directory kept: %s)", round, res.Err, work)
		return nil
	}
	moving := false
	for _, w := range ws {
		moving = moving || w.Kind == deployment.MoveLeader
	}
	for _, l := range res.Lines {
		if strings.HasPrefix(l, "leaseCatchup: checked") && l != "leaseCatchup: checked (minimum TTL expired)" {
			if moving {
				// Waived beside moveLeader (#101 item 10, option (b)): every new leader extends
				// the leases' expiries, so frequent transfers can keep the minimum-TTL lease alive
				// while leaseCatchup polls; its expiry path is exercised by the rounds without it.
				catchupWaived++
				t.Logf("round %d: leaseCatchup's minimum-TTL expiry requirement waived beside moveLeader (%d waivers so far)", round, catchupWaived)
			} else {
				t.Errorf("round %d: leaseCatchup did not observe the minimum-TTL lease expire", round)
			}
		}
		if err := cacheNonVacuous(l); err != nil {
			t.Errorf("round %d: %v", round, err)
		}
		if err := healthNonVacuous(l); err != nil {
			t.Errorf("round %d: %v", round, err)
		}
		if strings.HasPrefix(l, "stm: checked (puts 0,") {
			t.Errorf("round %d: no transfer committed: %q", round, l)
		}
		if strings.HasPrefix(l, "leasing: checked (") && strings.HasSuffix(l, ", from the cache 0)") {
			t.Errorf("round %d: leasing checked no reply from the cache: %q", round, l)
		}
	}
	os.RemoveAll(work)
	return res.Lines
}

// catchupWaived counts the rounds whose leaseCatchup minimum-TTL expiry requirement was waived
// because moveLeader ran beside it (deployRoundOf).
var catchupWaived int

// cacheNonVacuous checks a checked cache workload's result line (client.RunCache's note): its
// linearizability check saw successful gets of the cache overlapping successful Puts, and gets that
// read a Put's value. Other lines pass.
func cacheNonVacuous(l string) error {
	const pfx = "cache: checked ("
	if !strings.HasPrefix(l, pfx) {
		return nil
	}
	var puts, gets, overlapping, found int
	if _, err := fmt.Sscanf(l[len(pfx):], "puts %d, gets %d, overlapping %d, found %d", &puts, &gets, &overlapping, &found); err != nil {
		return fmt.Errorf("cache: unreadable note in %q", l)
	}
	if overlapping == 0 || found == 0 {
		return fmt.Errorf("cache: vacuous linearizability check: %q", l)
	}
	return nil
}

// healthNonVacuous checks a checked health workload's result line (client.RunHealth's note): both of its
// checks ran. Other lines pass.
func healthNonVacuous(l string) error {
	const pfx = "health: checked ("
	if !strings.HasPrefix(l, pfx) {
		return nil
	}
	var fresh, local int
	if _, err := fmt.Sscanf(l[len(pfx):], "fresh after healthy %d, local checks %d", &fresh, &local); err != nil {
		return fmt.Errorf("health: unreadable note in %q", l)
	}
	if fresh == 0 || local == 0 {
		return fmt.Errorf("health: a check never ran: %q", l)
	}
	return nil
}

// TestDist runs random deployments of three members, each with a mix of compatible workloads on
// client machines of their own, while members crash (kills, and power losses where the device
// mapper is available) and, on network namespaces, the network fails. It runs only with DIST_RUN
// set (minutes per deployment); -short runs one small deployment, otherwise DIST_ROUNDS (default
// 8: a round at FullSizes is short and may meet few faults) larger ones. The faults start once every workload's set-up is done (client.MainReady), or,
// with DIST_FAULTS=start, from the start; DIST_WANT=kind,... keeps only random deployments with a
// workload of those kinds; DIST_OPS=n sets the kv clients', the writers' and the cache's operations to n each.
// For a checked leaseCatchup run, TestDist also requires a listing that omits
// the minimum-TTL lease granted through the first member.
// Network namespaces need root with CAP_NET_ADMIN: without them, the test runs again where it
// can make them (robust.RerunTest: a container's root in a user namespace of its own, a non-root by
// sudo -n), and in the local mode (one loopback address, no network faults) if it cannot.
func TestDist(t *testing.T) {
	if os.Getenv("DIST_RUN") == "" {
		t.Skip("set DIST_RUN=1 to run (minutes per deployment; namespaces need root)")
	}
	if robust.RerunTest(t, "TestDist", "2h", testing.Short(), []string{"DIST_RUN=1", "DIST_ROUNDS=" + os.Getenv("DIST_ROUNDS"),
		"DIST_FAULTS=" + os.Getenv("DIST_FAULTS"), "DIST_WANT=" + os.Getenv("DIST_WANT"), "DIST_OPS=" + os.Getenv("DIST_OPS")}) {
		return
	}
	netns := robust.NetnsAvailable() == nil
	crash := robust.CrashKill
	if robust.PowerAvailable() == nil {
		crash = robust.CrashMixed
	}
	if testing.Short() {
		deployRound(t, 1, netns, crash, ShortSizes, 5*time.Minute)
		return
	}
	rounds := 8
	if s := os.Getenv("DIST_ROUNDS"); s != "" {
		if r, err := strconv.Atoi(s); err == nil && r > 0 {
			rounds = r
		}
	}
	for r := 1; r <= rounds && !t.Failed(); r++ {
		deployRound(t, r, netns, crash, FullSizes, 10*time.Minute)
	}
}

// TestMoveLeaderLeaseExpiry: the lease workloads' checks are still reached beside moveLeader (#101
// item 10, review 7905323901). Every new leader extends the leases' expiries (lessor.Promote), so
// frequent transfers could keep leaseExpiry's leases (the minimum TTL, 2 s) from ever expiring while it
// polls: its check would then never run, and it would end "no member's check ran". Each round runs
// leaseExpiry beside moveLeader at the full sizes, with the faults of TestDist, and requires leaseExpiry
// checked; it runs every round and reports in how many the check was reached. DIST_MOVE=0 drops
// moveLeader (the baseline); DIST_CATCHUP=1 adds leaseCatchup (whose minimum-TTL lease deployRound
// requires to be seen expiring, except beside moveLeader, where the requirement is waived).
// Like TestDist it runs only with DIST_RUN set; DIST_ROUNDS rounds (default 3).
func TestMoveLeaderLeaseExpiry(t *testing.T) {
	if os.Getenv("DIST_RUN") == "" {
		t.Skip("set DIST_RUN=1 to run (minutes per deployment; namespaces need root)")
	}
	if robust.RerunTest(t, "TestMoveLeaderLeaseExpiry", "2h", testing.Short(), []string{"DIST_RUN=1", "DIST_ROUNDS=" + os.Getenv("DIST_ROUNDS"), "DIST_MOVE=" + os.Getenv("DIST_MOVE"), "DIST_CATCHUP=" + os.Getenv("DIST_CATCHUP")}) {
		return
	}
	netns := robust.NetnsAvailable() == nil
	crash := robust.CrashKill
	if robust.PowerAvailable() == nil {
		crash = robust.CrashMixed
	}
	rounds := 3
	if s := os.Getenv("DIST_ROUNDS"); s != "" {
		if r, err := strconv.Atoi(s); err == nil && r > 0 {
			rounds = r
		}
	}
	ws := []Workload{{Kind: deployment.LeaseExpiry}}
	if os.Getenv("DIST_CATCHUP") == "1" {
		ws = append(ws, Workload{Kind: deployment.LeaseCatchup})
	}
	if os.Getenv("DIST_MOVE") != "0" {
		ws = append(ws, Workload{Kind: deployment.MoveLeader, Clients: FullSizes.MoveLoops, Ops: FullSizes.MoveRounds})
	}
	expiry, catchup := 0, 0
	for r := 1; r <= rounds; r++ {
		lines := deployRoundOf(t, r, netns, crash, FullSizes, ws, 10*time.Minute)
		ok := false
		for _, l := range lines {
			ok = ok || l == "leaseExpiry: checked"
			if l == "leaseCatchup: checked (minimum TTL expired)" {
				catchup++
			}
		}
		if !ok {
			t.Errorf("round %d: leaseExpiry's check was not reached: %v", r, lines)
			continue
		}
		expiry++
	}
	t.Logf("workloads %v: leaseExpiry's check reached in %d of %d rounds, leaseCatchup's minimum-TTL lease seen expiring in %d",
		ws, expiry, rounds, catchup)
}

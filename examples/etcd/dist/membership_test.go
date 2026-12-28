package dist

import (
	"fmt"
	"os"
	"slices"
	"testing"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/memberchange"
	"github.com/mit-pdos/etcd-grove/examples/lib/robust"
)

func TestMembershipProcesses(t *testing.T) {
	if os.Getenv("DIST_RUN") == "" {
		t.Skip("set DIST_RUN=1 to run the deployment")
	}
	for _, count := range []int{1, 3} {
		t.Run(fmt.Sprintf("%d-voters", count), func(t *testing.T) { membershipProcesses(t, count) })
	}
}

func membershipProcesses(t *testing.T, count int) {
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	n := robust.LocalNetwork()
	defer n.Close()
	ms, addr, err := MemberMachines(n, count, 25200)
	if err != nil {
		t.Fatal(err)
	}
	ws := []Workload{{Kind: deployment.KV, Clients: 3, Ops: 30}}
	nms, ns, err := NodeMachines(n, ws)
	if err != nil {
		t.Fatal(err)
	}
	d, err := RandomDeployment(fmt.Sprintf("mc%d", os.Getpid()), count, addr, ws, ns)
	if err != nil {
		t.Fatal(err)
	}
	cfg := robust.Config{Crash: robust.CrashKill, Deadline: time.Minute}
	r, err := robust.NewRun(cfg, robust.Command{Path: exe, Env: []string{"DIST_PROC=1"}}, n, t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	d.Cfg = deployment.ServerCfg{SnapCount: 10000, CatchUp: 100}
	for i := range d.Members {

		d.Members[i].Health = ""
		d.Members[i].StopAfter = 0
	}
	c, err := StartWithMembership(d, r, n, ms, nms)
	if err != nil {
		r.Stop()
		t.Fatal(err)
	}
	defer c.Stop()
	defer r.Stop()
	if c.membership == nil || !slices.Contains(c.machines, c.membership.Machine) {
		t.Fatal("missing membership machine")
	}
	if res := c.Run(); res.Err != nil || res.Checked() != 2 {
		t.Fatalf("expected checked KV and membership runs, got %v: %v", res.Lines, res.Err)
	}
}

func TestMembershipPlan(t *testing.T) {
	ws := []Workload{{Kind: deployment.KV, Clients: 2, Ops: 20}}
	d, err := RandomDeployment("member", 1, func(int) (string, string) { return "127.0.0.1:2380", "127.0.0.1:2379" }, ws, testNodes(ws))
	if err != nil {
		t.Fatal(err)
	}
	d.Members[0].Health = ""
	d.Members[0].StopAfter = 0
	const peer, next, client = "127.0.0.1:2470", "127.0.0.1:2471", "127.0.0.1:2472"
	if !memberchange.Eligible(d) || !freshAddresses(d, peer, next, client) {
		t.Fatal("valid plan rejected")
	}
	for _, bad := range []string{"", d.Nodes[0][0], d.Members[0].Peer, d.Members[0].Client, peer, next} {
		if freshAddresses(d, peer, next, bad) {
			t.Errorf("accepted %q", bad)
		}
	}
	d.Members[0].Name = "joining"
	if memberchange.Eligible(d) {
		t.Error("duplicate name accepted")
	}
	d.Members[0].Name = "a"
	d.Cfg.Auth = true
	if memberchange.Eligible(d) {
		t.Error("auth accepted")
	}
}

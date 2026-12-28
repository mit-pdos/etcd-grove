package dist

import (
	"fmt"
	"os"
	"testing"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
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
	addMembership(&d, ms[0].IP)
	nms = append(nms, nil)
	if err := WellFormed(d); err != nil {
		r.Stop()
		t.Fatal(err)
	}
	c, err := Start(d, r, n, ms, nms)
	if err != nil {
		r.Stop()
		t.Fatal(err)
	}
	defer c.Stop()
	defer r.Stop()
	if res := c.Run(); res.Err != nil || res.Checked() != 2 {
		t.Fatalf("expected checked KV and membership runs, got %v: %v", res.Lines, res.Err)
	}
}

// All processes on LocalNetwork share one loopback address.
func addMembership(d *Deployment, ip string) {
	d.Joining = deployment.Joining{Peer: ip + ":2470", Next: ip + ":2471", Client: ip + ":2472", Dir: "/tmp"}
	d.Workloads = append(d.Workloads, Workload{Kind: deployment.Membership, Ops: 12})
	d.Nodes = append(d.Nodes, nil)
}

func TestMembershipPlan(t *testing.T) {
	ws := []Workload{{Kind: deployment.KV, Clients: 2, Ops: 20}}
	d, err := RandomDeployment("member", 1, func(int) (string, string) { return "127.0.0.1:2380", "127.0.0.1:2379" }, ws, testNodes(ws))
	if err != nil {
		t.Fatal(err)
	}
	addMembership(&d, "127.0.0.1")
	if err := WellFormed(d); err != nil {
		t.Fatal(err)
	}
	p := d.Joining
	for _, a := range []string{p.Peer, p.Next, p.Client} {
		if readProxyAddrOK(d, a) {
			t.Errorf("proxy address %s collides with learner", a)
		}
	}
	for _, bad := range []string{"", "bad", d.Nodes[0][0], d.Members[0].Peer, d.Members[0].Client, d.Members[0].Health, p.Peer, p.Next} {
		d.Joining.Client = bad
		if WellFormed(d) == nil {
			t.Errorf("accepted client address %q", bad)
		}
	}
	d.Joining = p
	d.Joining.Dir = "/"
	if WellFormed(d) == nil {
		t.Error("accepted arbitrary scratch parent")
	}
	d.Joining = p
	d.Workloads[1].Ops = 0
	if WellFormed(d) == nil {
		t.Error("accepted zero steps")
	}
	d.Workloads[1].Ops = 1
	d.Members[0].Name = "joining"
	if WellFormed(d) == nil {
		t.Error("accepted duplicate name")
	}
	d.Members[0].Name = "member-0"
	d.Members[0].StopAfter = 1
	d.Workloads = d.Workloads[1:]
	d.Nodes = d.Nodes[1:]
	if err := WellFormed(d); err != nil {
		t.Fatal(err)
	}
	addMembership(&d, "127.0.0.1")
	if WellFormed(d) == nil {
		t.Error("accepted two membership writers")
	}
}

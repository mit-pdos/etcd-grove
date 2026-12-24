package dist

import (
	"fmt"
	"os"
	"slices"
	"testing"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/lib/robust"
)

func TestReadProxyPlan(t *testing.T) {
	ws := []Workload{{Kind: deployment.KV, Clients: 3, Ops: 10}}
	d, err := RandomDeployment("plan", 1, func(int) (string, string) {
		return "127.0.0.1:2380", "127.0.0.1:2379"
	}, ws, testNodes(ws))
	if err != nil {
		t.Fatal(err)
	}
	const p = "127.0.0.1:2390"
	if !readProxyEligible(d, 2) || !readProxyEligible(d, 3) || readProxyEligible(d, 0) || readProxyEligible(d, 4) {
		t.Fatal("incorrect prefix bounds")
	}
	if !readProxyAddrOK(d, p) {
		t.Fatal("fresh proxy address rejected")
	}
	c := Cluster{file: "d", proxyAddr: p, readCount: 2}
	if !slices.Equal(c.nodeArgs(deployment.KV, 1, 4), []string{RoleReadNode, "d", "4", p}) ||
		!slices.Equal(c.nodeArgs(deployment.KV, 2, 5), []string{RoleNode, "d", "5"}) ||
		!slices.Equal(c.nodeArgs(deployment.Watch, 0, 0), []string{RoleNode, "d", "0"}) {
		t.Error("routing changed a node index or selected the wrong client")
	}
	m := d.Members[0]
	for _, bad := range []string{"", "localhost:80", m.Client, m.Peer, m.Health, d.Nodes[0][2]} {
		if readProxyAddrOK(d, bad) {
			t.Errorf("invalid proxy address %q accepted", bad)
		}
	}
	d.Workloads[0].Kind = deployment.Watch
	if readProxyEligible(d, 1) {
		t.Error("proxy selected without a KV workload")
	}
	d.Workloads[0].Kind = deployment.KV
	d.Token = ""
	if readProxyEligible(d, 1) {
		t.Error("proxy selected for an invalid deployment")
	}
}

// TestReadProxyProcesses runs one member, one stable proxy, two routed clients,
// a direct client and the ordinary KV orchestrator in separate processes.
func TestReadProxyProcesses(t *testing.T) {
	if os.Getenv("DIST_RUN") == "" {
		t.Skip("set DIST_RUN=1 to run the deployment")
	}
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	n := robust.LocalNetwork()
	defer n.Close()
	ms, addr, err := MemberMachines(n, 1, 21000)
	if err != nil {
		t.Fatal(err)
	}
	ws := []Workload{{Kind: deployment.KV, Clients: 3, Ops: 30}}
	nms, ns, err := NodeMachines(n, ws)
	if err != nil {
		t.Fatal(err)
	}
	d, err := RandomDeployment(fmt.Sprintf("rp%d", os.Getpid()), 1, addr, ws, ns)
	if err != nil {
		t.Fatal(err)
	}
	cfg := robust.Config{Crash: robust.CrashKill, Deadline: time.Minute}
	r, err := robust.NewRun(cfg, robust.Command{Path: exe, Env: []string{"DIST_PROC=1"}}, n, t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	c, err := StartWithReadProxy(d, r, n, ms, nms, 2)
	if err != nil {
		r.Stop()
		t.Fatal(err)
	}
	defer c.Stop()
	defer r.Stop()
	if c.proxy == nil || !slices.Contains(c.machines, c.proxy) || c.readCount != 2 {
		t.Fatal("missing proxy or wrong routed prefix")
	}
	if res := c.Run(); res.Err != nil || res.Checked() != 1 {
		t.Fatalf("expected a checked KV run, got %v: %v", res.Lines, res.Err)
	}
}

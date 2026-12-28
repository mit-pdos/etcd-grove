package dist

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"testing"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/client"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/lib/robust"
)

func TestBackupWellFormed(t *testing.T) {
	addr := func(i int) (string, string) {
		return fmt.Sprintf("127.0.0.1:%d", 2380+2*i), fmt.Sprintf("127.0.0.1:%d", 2379+2*i)
	}
	b := Workload{Kind: deployment.Backup}
	if b.Kind != 24 || b.Kind.String() != "backup" || deployment.NodeCount(b) != 0 {
		t.Fatalf("bad backup kind %v", b.Kind)
	}
	for _, tc := range []struct {
		k  int
		ws []Workload
		ok bool
	}{
		{1, []Workload{b}, true},
		{1, []Workload{b, {Kind: deployment.PutGet}, {Kind: deployment.Durable, Clients: 1}}, true},
		{1, []Workload{{Kind: deployment.KV, Clients: 2, Ops: 2}, b}, true},
		{1, []Workload{b, {Kind: deployment.Quota}}, true},
		{1, []Workload{b, {Kind: deployment.Health, Clients: 1, Ops: 1}}, true},
		{1, []Workload{b, b}, false},
		{1, []Workload{b, {Kind: deployment.Auth}}, false},
		{2, []Workload{b}, false},
	} {
		d, err := RandomDeployment("backup", tc.k, addr, tc.ws, testNodes(tc.ws))
		if (err == nil) != tc.ok {
			t.Errorf("%d members with %v: %v", tc.k, tc.ws, err)
		}
		if !tc.ok {
			result := client.MainDeployment(d, 0, func() { t.Fatal("invalid backup reached setup") })
			if result.Checked || result.Why != "the deployment is not well formed" {
				t.Errorf("invalid backup reached the checker: %v", result)
			}
		}
	}
}

func TestBackupEnvironment(t *testing.T) {
	if r := client.RunBackup("../invalid"); r.Checked || r.Why != "invalid backup address" {
		t.Fatalf("invalid address accepted: %v", r)
	}
	for _, k := range []string{"HTTP_PROXY", "http_proxy", "HTTPS_PROXY", "https_proxy", "ETCD_VERIFY"} {
		t.Run(k, func(t *testing.T) {
			t.Setenv(k, "enabled")
			if r := client.RunBackup("127.0.0.1:2379"); r.Checked || r.Why == "Save failed" {
				t.Fatalf("backup attempted with %s set: %v", k, r)
			}
		})
	}
}

func TestBackupProcesses(t *testing.T) {
	if os.Getenv("DIST_RUN") == "" {
		t.Skip("set DIST_RUN=1 to run the deployment")
	}
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	n := robust.LocalNetwork()
	defer n.Close()
	ms, addr, err := MemberMachines(n, 1, 24580)
	if err != nil {
		t.Fatal(err)
	}
	ws := []Workload{{Kind: deployment.PutGet}, {Kind: deployment.Backup}}
	nms, ns, err := NodeMachines(n, ws)
	if err != nil {
		t.Fatal(err)
	}
	d, err := RandomDeployment(fmt.Sprintf("bk%d", os.Getpid()), 1, addr, ws, ns)
	if err != nil {
		t.Fatal(err)
	}
	cfg := robust.Config{Crash: robust.CrashKill, Deadline: time.Minute}
	r, err := robust.NewRun(cfg, robust.Command{Path: exe, Env: []string{"DIST_PROC=1"}}, n, t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	c, err := Start(d, r, n, ms, nms)
	if err != nil {
		r.Stop()
		t.Fatal(err)
	}
	defer c.Stop()
	defer r.Stop()
	if len(c.clients) != 2 || !slices.Contains(c.machines, c.clients[1]) || len(c.machines) != 3 {
		t.Fatal("expected one voter and two stable clients")
	}
	if res := c.Run(); res.Err != nil || !slices.Equal(res.Lines, []string{"putget: checked", "backup: checked"}) {
		t.Fatalf("expected both checks to run, got %v: %v", res.Lines, res.Err)
	}
	t.Logf("both ordinary clients checked against %s", d.Members[0].Client)
	for _, path := range []string{"db", "before", "out/member/snap/db"} {
		ms, err := filepath.Glob(filepath.Join(r.Work(), "backup-*", path))
		if err != nil || len(ms) != 1 {
			t.Fatalf("expected one private %s, got %v: %v", path, ms, err)
		}
	}
}

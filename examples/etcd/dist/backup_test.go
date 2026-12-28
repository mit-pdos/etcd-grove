package dist

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"testing"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/lib/robust"
)

func TestBackupEligible(t *testing.T) {
	addr := func(i int) (string, string) {
		return fmt.Sprintf("127.0.0.1:%d", 2380+2*i), fmt.Sprintf("127.0.0.1:%d", 2379+2*i)
	}
	makeDeployment := func(k int, ws ...Workload) Deployment {
		d, err := RandomDeployment("backup", k, addr, ws, testNodes(ws))
		if err != nil {
			t.Fatal(err)
		}
		return d
	}
	pg := Workload{Kind: deployment.PutGet}
	d := makeDeployment(1, pg)
	if !backupEligible(d) {
		t.Fatal("eligible PutGet rejected")
	}
	if err := runBackup(d, "", 2); err == nil {
		t.Fatal("invalid client index")
	}
	bad, auth := d, d
	bad.Token = ""
	auth.Cfg.Auth = true
	for _, excluded := range []Deployment{
		{}, bad, auth, makeDeployment(2, pg), makeDeployment(1, Workload{Kind: deployment.Compact}),
		makeDeployment(1, pg, Workload{Kind: deployment.Compact}),
	} {
		if backupEligible(excluded) {
			t.Errorf("invalid plan accepted: %+v", excluded)
		}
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
	ws := []Workload{{Kind: deployment.PutGet}}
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
	c, err := StartWithBackup(d, r, n, ms, nms)
	if err != nil {
		r.Stop()
		t.Fatal(err)
	}
	defer c.Stop()
	defer r.Stop()
	if c.backup == nil || !slices.Contains(c.machines, c.backup) || len(c.machines) != 3 {
		t.Fatal("expected one voter and two stable clients")
	}
	if res := c.Run(); res.Err != nil || !slices.Equal(res.Lines, []string{"putget: checked", "backup: checked"}) {
		t.Fatalf("expected both checks to run, got %v: %v", res.Lines, res.Err)
	}
	for _, path := range []string{"db", "before", "out/member/snap/db"} {
		ms, err := filepath.Glob(filepath.Join(r.Work(), "backup-*", path))
		if err != nil || len(ms) != 1 {
			t.Fatalf("expected one private %s, got %v: %v", path, ms, err)
		}
	}
}

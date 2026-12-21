package dist

import (
	"fmt"
	"os"
	"testing"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/server"
	"github.com/mit-pdos/etcd-grove/examples/lib/robust"
)

func TestMembershipDeployment(t *testing.T) {
	addr := func(i int) (string, string) {
		return fmt.Sprintf("10.77.%d.1:2380", i+1), fmt.Sprintf("10.77.%d.1:2379", i+1)
	}
	ws := []Workload{{Kind: deployment.Membership}}
	d, err := RandomDeployment("mc", 4, addr, ws, testNodes(ws))
	if err != nil {
		t.Fatal(err)
	}
	for i := range d.Members {
		c := server.ConfigOf(d, i)
		want := 3
		if i == 3 {
			want = 4
		}
		if !c.Reconfigure || c.Join != (i == 3) || len(c.Cluster) != want {
			t.Fatalf("member %d: %+v", i, c)
		}
	}
	if len(d.Endpoints()) != 3 || len(d.InitialIDs()) != 3 {
		t.Fatal("wrong initial voters")
	}
	for _, id := range []uint64{1 << 16, 1<<64 - 1, 1<<64 - 2, d.InitialIDs()[1] ^ (1 << 32)} {
		if d.JoinIDOk(id) {
			t.Fatalf("accepted join ID %x", id)
		}
	}
	bad := d
	bad.Members = d.Members[:3]
	if WellFormed(bad) == nil {
		t.Error("accepted two original voters")
	}
	bad = d
	bad.Workloads = append(ws, Workload{Kind: deployment.Maint})
	bad.Nodes = testNodes(bad.Workloads)
	if WellFormed(bad) == nil {
		t.Error("accepted another workload")
	}
}

// TestMembership drives the four real processes. Check reachability without
// faults, then allow unknown outcomes under crashes.
func TestMembership(t *testing.T) {
	if os.Getenv("DIST_RUN") == "" {
		t.Skip("set DIST_RUN=1 to run")
	}
	for i, pause := range []time.Duration{0, 2 * time.Second} {
		t.Run(fmt.Sprint(i), func(t *testing.T) {
			exe, err := os.Executable()
			if err != nil {
				t.Fatal(err)
			}
			n, err := robust.NewNetworkOrLocal(false, "ed")
			if err != nil {
				t.Fatal(err)
			}
			defer n.Close()
			ms, addr, err := MemberMachines(n, 4, 24000+os.Getpid()%2000)
			if err != nil {
				t.Fatal(err)
			}
			ws := []Workload{{Kind: deployment.Membership}}
			d, err := RandomDeployment(fmt.Sprintf("mc%d-%d", os.Getpid(), i), 4, addr, ws, testNodes(ws))
			if err != nil {
				t.Fatal(err)
			}
			cfg := robust.Config{Crash: robust.CrashKill, CrashPause: pause, Downtime: time.Second, Deadline: time.Minute, SetupWait: time.Minute}
			r, err := robust.NewRun(cfg, robust.Command{Path: exe, Env: []string{"DIST_PROC=1"}}, n, t.TempDir())
			if err != nil {
				t.Fatal(err)
			}
			c, err := Start(d, r, n, ms, [][]*robust.Machine{{}})
			if err != nil {
				r.Stop()
				t.Fatal(err)
			}
			defer c.Stop()
			defer r.Stop()
			res := c.Run()
			t.Logf("%v, %v, %v", d, &r.Stats, res.Lines)
			if res.Err != nil || (pause == 0 && res.Checked() != 1) {
				t.Fatalf("membership run: %+v", res)
			}
		})
	}
}

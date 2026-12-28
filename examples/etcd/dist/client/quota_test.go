package client

import (
	"fmt"
	"math/rand/v2"
	"os"
	"testing"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/server"
	"github.com/mit-pdos/etcd-grove/examples/lib/walarea"
)

// TestQuotaThreeMembers: the quota workload against three in-process members with a quota of 1 MiB: checked,
// with every write refused while the alarm is on, the databases full or emptied, and a write accepted once it
// is disarmed.
func TestQuotaThreeMembers(t *testing.T) {
	d := deployment.Deployment{Cfg: deployment.ServerCfg{SnapCount: 100, CatchUp: 5, Quota: 1 << 20},
		Workloads: []deployment.Workload{{Kind: deployment.Quota}}, Nodes: [][]string{{}}}
	base := 24000 + 10*rand.IntN(700)
	for i := 0; i < 3; i++ {
		name := fmt.Sprintf("quota%d-%d", os.Getpid(), i)
		t.Cleanup(func() {
			os.RemoveAll(walarea.Area(name))
			os.RemoveAll(walarea.DataDir(name))
		})
		d.Members = append(d.Members, deployment.Member{Name: name, Peer: fmt.Sprintf("127.0.0.1:%d", base+i),
			Client: fmt.Sprintf("127.0.0.1:%d", base+3+i), BlockingDefrag: i == 0})
	}
	for n := 0; d.Token == "" || !deployment.IdsOk(d); n++ {
		d.Token = fmt.Sprintf("quota-%d", n)
	}
	if err := deployment.WellFormed(d); err != nil {
		t.Fatal(err)
	}
	for i := range d.Members {
		go server.MainDeployment(d, i) // until the test's process ends
	}
	if !AwaitAccept(d.Endpoints()) || !AwaitCluster(d.Endpoints()) {
		t.Fatal("the cluster never served a read")
	}
	r := MainDeployment(d, 0, func() {})
	t.Logf("quota: %v", r)
	var puts, refused, refusedEmpty int
	var emptied, again bool
	if _, err := fmt.Sscanf(r.Note, "puts %d, refused %d, refused emptied %d, emptied %t, written again %t",
		&puts, &refused, &refusedEmpty, &emptied, &again); err != nil || !r.Checked {
		t.Fatalf("not checked: %v (%v)", r, err)
	}
	if puts == 0 || refused != 6 || refusedEmpty != 6 || !emptied || !again {
		t.Fatalf("a step failed: %v", r)
	}
}

package leasecatchup

import (
	"testing"

	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/client"
	"github.com/mit-pdos/etcd-grove/examples/lib/walarea"
)

// Exercise the distributed client's expiry observation on a real three-member cluster,
// even when TestDist's random workload selection does not include leaseCatchup.
func TestDistCatchUpExpiry(t *testing.T) {
	t.Chdir(t.TempDir())
	cfg := configAt(24700, "lcdist")
	walarea.Reset(t, cfg.Name1, cfg.Name2, cfg.Name3)
	srvs := realStart(t)(cfg, zap.NewNop())
	t.Cleanup(func() {
		for _, s := range srvs {
			s.HardStop()
		}
	})
	ready := false
	r := client.RunLeaseCatchup([]string{cfg.Bridge1, cfg.Bridge2, cfg.Bridge3}, func() { ready = true })
	if !ready || !r.Checked || r.Note != "minimum TTL expired" {
		t.Fatalf("leaseCatchup ready %v, result %+v", ready, r)
	}
}

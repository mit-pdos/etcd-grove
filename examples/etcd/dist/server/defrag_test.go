package server

import (
	"testing"

	"go.etcd.io/etcd/server/v3/features"
	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
)

// Each member chooses its defrag mode independently. Starting another member
// must leave the first member's gate unchanged.
func TestMemberDefragMode(t *testing.T) {
	d := deployment.Deployment{Members: []deployment.Member{
		{Name: "default"},
		{Name: "blocking", BlockingDefrag: true},
	}}
	for _, checks := range []bool{false, true} {
		d.Cfg.InitialCorruptCheck = checks
		if checks {
			d.Cfg.CompactHashCheckTime = 1
		}
		a := serverConfig(ConfigOf(d, 0), zap.NewNop()).ServerFeatureGate
		b := serverConfig(ConfigOf(d, 1), zap.NewNop()).ServerFeatureGate
		if !a.Enabled(features.NonBlockingDefrag) || b.Enabled(features.NonBlockingDefrag) {
			t.Errorf("incorrect per-member defrag modes with corruption checks %v", checks)
		}
		if a.Enabled(features.InitialCorruptCheck) != checks || b.Enabled(features.InitialCorruptCheck) != checks ||
			a.Enabled(features.CompactHashCheck) != checks || b.Enabled(features.CompactHashCheck) != checks {
			t.Errorf("defrag mode changed corruption settings, want %v", checks)
		}
	}
}

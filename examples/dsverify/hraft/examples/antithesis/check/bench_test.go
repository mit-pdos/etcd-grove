package check_test

import (
	"testing"

	"github.com/hashicorp/raft/examples/antithesis/check"
)

// BenchmarkSnap checks Antithesis's longest recorded stream (traces/snap, 12,511 events).
func BenchmarkSnap(b *testing.B) {
	evs := readStream(b, "testdata/traces/snap.ndjson.gz")
	cfg := check.ConfigByName("RaftBinding.cfg")
	for i := 0; i < b.N; i++ {
		if v := check.Check(cfg, evs); v.Kind != check.Accepted {
			b.Fatal(v)
		}
	}
}

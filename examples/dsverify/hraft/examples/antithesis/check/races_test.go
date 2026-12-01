package check_test

// The tracer race S (notes/hraft-antithesis-h2-refinement.md, 12.0 S and 12.0.S), pinned: the
// stream the tracer emits when a goroutine other than raft's main one reports the role (syncRole)
// before an answered TimeoutNow reply is reported is REJECTED at its last event (a follower's term
// adoption taken for an election that pre-vote does not allow); the same run with the reply
// reported first is ACCEPTED. The streams are testdata/races/gen-races.py's.

import (
	"path/filepath"
	"testing"

	"github.com/hashicorp/raft/examples/antithesis/check"
	"github.com/hashicorp/raft/examples/antithesis/check/ndjson"
)

func TestRaceSyncRoleBeforeTimeoutNowReply(t *testing.T) {
	cfg := check.ConfigByName("RaftBinding.cfg")
	for _, c := range []struct {
		file string
		kind check.Kind
		k    int
	}{
		// raft3's adoption of term 5 as a follower (event 83): the binding has it a candidate since
		// the TimeoutNow reply (event 73) came after the follower role (event 71).
		{"syncrole-before-timeoutnow-reply.ndjson", check.Rejected, 83},
		{"syncrole-before-timeoutnow-reply-fixed.ndjson", check.Accepted, 83},
	} {
		evs, err := ndjson.ReadFile(filepath.Join("testdata", "races", c.file))
		if err != nil {
			t.Fatal(err)
		}
		v := check.Check(cfg, evs)
		if v.Kind != c.kind || v.K != c.k {
			t.Errorf("%s: %v, want kind %v at %d", c.file, v, c.kind, c.k)
		}
	}
}

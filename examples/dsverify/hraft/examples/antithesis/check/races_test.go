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

// The binding gap S2 (notes/hraft-antithesis-h2-refinement.md, 12.3.A), pinned: a TimeoutNow received
// while raft's main loop has not yet taken it, the node becoming a candidate on its own first (the
// binding takes that role report for the TimeoutNow) and leader, then taking the TimeoutNow and electing
// without pre-vote: REJECTED at that election's term write (event 55). The control, the same run with the
// TimeoutNow received only once the node leads, is ACCEPTED. The streams are testdata/races/gen-s2.py's.
func TestRaceTimeoutNowAfterOwnCandidacy(t *testing.T) {
	cfg := check.ConfigByName("RaftBinding.cfg")
	for _, c := range []struct {
		file string
		kind check.Kind
		k    int
	}{
		{"s2-timeoutnow-after-own-candidacy.ndjson", check.Rejected, 55},
		{"s2-control-received-as-leader.ndjson", check.Accepted, 55},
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

// Fix (b) of S2 (notes/hraft-antithesis-h2-refinement.md, 12.5), pinned on the same runs: the tracer reporting a
// TimeoutNow's receive together with its reply (immediately before it) accepts S2's run and its control; S's run
// stays REJECTED (S needs its own fix) and S's fixed run ACCEPTED. The naive form (the receive reported once the
// deliverer's handoff returns, which main's own flush can overtake) is REJECTED even on the control. TLC agrees on
// the four -b2 streams (helper hg, 2026-12-01). The streams are testdata/races/gen-b2.py's.
func TestRaceTimeoutNowRecvWithReply(t *testing.T) {
	cfg := check.ConfigByName("RaftBinding.cfg")
	for _, c := range []struct {
		file string
		kind check.Kind
		k    int
	}{
		{"s2-timeoutnow-after-own-candidacy-b2.ndjson", check.Accepted, 55},
		{"s2-control-received-as-leader-b2.ndjson", check.Accepted, 55},
		{"syncrole-before-timeoutnow-reply-b2.ndjson", check.Rejected, 83},
		{"syncrole-before-timeoutnow-reply-fixed-b2.ndjson", check.Accepted, 83},
		{"s2-timeoutnow-after-own-candidacy-naive.ndjson", check.Rejected, 55},
		{"s2-control-received-as-leader-naive.ndjson", check.Rejected, 55},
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

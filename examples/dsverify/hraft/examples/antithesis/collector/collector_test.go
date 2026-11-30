package collector

import (
	"testing"

	"github.com/hashicorp/raft/examples/antithesis/check"
	"github.com/hashicorp/raft/examples/antithesis/tracer"
)

type memDump struct{ ks []uint64 }

func (d *memDump) Event(ev *check.Event, gen, seq, k uint64) { d.ks = append(d.ks, k) }

// boot is node's boot report of a fresh bootstrapped log of one configuration entry.
func boot(node string) check.Event {
	return check.Event{Has: check.FE | check.FNode | check.FTerm | check.FVoteTerm | check.FVoteFor |
		check.FFirstIndex | check.FLastIndex | check.FLastTerm | check.FSnapIndex | check.FSnapTerm,
		E: "boot", Node: node, Term: 1, FirstIndex: 1, LastIndex: 1, LastTerm: 1}
}

// TestProtocol: duplicates and stale generations are acknowledged and dropped, a new generation
// starts at its boot, reports out of sequence or of an unknown node are refused, and the accepted
// ones reach the checker (which accepts the boots) and the dump in order.
func TestProtocol(t *testing.T) {
	d := &memDump{}
	s := New(3, check.NewConfig([]string{"raft1", "raft2", "raft3"}, "", true, true), d)
	steps := []struct {
		node     uint64
		gen, seq uint64
		ok, err  bool
	}{
		{1, 1, 1, true, false},
		{1, 1, 1, false, false}, // resent
		{2, 1, 1, true, false},
		{2, 1, 3, false, true}, // a gap
		{4, 1, 1, false, true}, // no such node
		{0, 1, 1, false, true},
		{3, 1, 1, true, false},
		{2, 0, 9, false, false}, // stale
	}
	for i, st := range steps {
		ack := new(tracer.Ack)
		err := s.Report(&tracer.Report{Node: st.node, Gen: st.gen, Seq: st.seq, Ev: boot(tracer.Name(string(rune('0' + st.node))))}, ack)
		if (err != nil) != st.err || ack.Accepted != st.ok {
			t.Fatalf("step %d: accepted %v err %v, want %v %v", i, ack.Accepted, err, st.ok, st.err)
		}
	}
	if len(d.ks) != 3 || d.ks[2] != 3 || s.c.Done {
		t.Fatalf("dump %v, done %v", d.ks, s.c.Done)
	}
}

// TestBounds: a report with a number past the bound is refused, and so is every report after it.
func TestBounds(t *testing.T) {
	s := New(3, check.NewConfig([]string{"raft1", "raft2", "raft3"}, "", true, true), nil)
	ev := boot("raft1")
	ev.Term = 1 << 61
	if err := s.Report(&tracer.Report{Node: 1, Gen: 1, Seq: 1, Ev: ev}, new(tracer.Ack)); err == nil {
		t.Fatal("accepted a report past the bound")
	}
	if err := s.Report(&tracer.Report{Node: 2, Gen: 1, Seq: 1, Ev: boot("raft2")}, new(tracer.Ack)); err == nil {
		t.Fatal("accepted a report after the stream stopped")
	}
}

// TestReject: a report the checker rejects panics the collector.
func TestReject(t *testing.T) {
	s := New(3, check.NewConfig([]string{"raft1", "raft2", "raft3"}, "", true, true), nil)
	if err := s.Report(&tracer.Report{Node: 1, Gen: 1, Seq: 1, Ev: boot("raft1")}, new(tracer.Ack)); err != nil {
		t.Fatal(err)
	}
	ev := check.Event{Has: check.FE | check.FNode | check.FRole, E: "role", Node: "raft1", Role: "leader"}
	defer func() {
		if recover() == nil {
			t.Fatal("no panic")
		}
	}()
	s.Report(&tracer.Report{Node: 1, Gen: 1, Seq: 2, Ev: ev}, new(tracer.Ack))
}

package collector

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/hashicorp/raft/examples/antithesis/tracer"
)

// TestProtocol: duplicates and stale generations are acknowledged and dropped, a new generation
// starts at its boot, and accepted lines get k, node, boot and seq.
func TestProtocol(t *testing.T) {
	path := filepath.Join(t.TempDir(), "stream.ndjson")
	s, err := New(path, AcceptAll{})
	if err != nil {
		t.Fatal(err)
	}
	send := func(node string, gen, seq uint64, ev string) bool {
		ack := new(tracer.Ack)
		if err := s.Report(&tracer.Report{Node: node, Gen: gen, Seq: seq, Ev: []byte(ev)}, ack); err != nil {
			t.Fatal(err)
		}
		return ack.Accepted
	}
	steps := []struct {
		node     string
		gen, seq uint64
		ok       bool
	}{
		{"raft1", 1, 1, true},
		{"raft1", 1, 2, true},
		{"raft1", 1, 2, false}, // resent
		{"raft2", 1, 1, true},
		{"raft1", 2, 1, true},  // restart
		{"raft1", 1, 3, false}, // the old incarnation's late report
		{"raft1", 2, 2, true},
	}
	for i, st := range steps {
		if got := send(st.node, st.gen, st.seq, `{"e":"role","role":"follower","n":18446744073709551615}`); got != st.ok {
			t.Fatalf("step %d: accepted %v, want %v", i, got, st.ok)
		}
	}
	if s.Dups != 1 || s.Stale != 1 {
		t.Fatalf("dups %d stale %d", s.Dups, s.Stale)
	}
	b, _ := os.ReadFile(path)
	lines := strings.Split(strings.TrimSpace(string(b)), "\n")
	if len(lines) != 5 {
		t.Fatalf("%d lines", len(lines))
	}
	want := `{"boot":"2","e":"role","k":5,"n":18446744073709551615,"node":"raft1","role":"follower","seq":2}`
	if lines[4] != want {
		t.Fatalf("line 5: %s", lines[4])
	}
	for _, bad := range []tracer.Report{{Node: "raft2", Gen: 1, Seq: 3}, {Node: "raft2", Gen: 3, Seq: 2}} {
		func() {
			defer func() {
				if recover() == nil {
					t.Fatalf("no panic on %+v", bad)
				}
			}()
			bad.Ev = []byte(`{"e":"role"}`)
			s.Report(&bad, new(tracer.Ack))
		}()
	}
}

package collector

import (
	"encoding/json"
	"fmt"
)

// Steps is the Verifier of the properties of a single node that Antithesis's driver asserts on
// the stream whether or not the TLA+ check runs (antithesis-fm/driver/src/steps.rs, ported): a
// node's current term and vote term never decrease, it votes for at most one candidate per term,
// it never truncates committed or applied entries, it installs only a snapshot newer than its
// state machine, and it hands its state machine entries in increasing index order, within its
// commit index. They need nothing from the model; a harness bug or a gross raft bug trips them
// before the checker is in.
type Steps struct {
	nodes map[string]*stepNode
}

type stepNode struct {
	term, voteTerm uint64
	voteFor, cand  string
	applied, snap  uint64
	installing     uint64
}

// NewSteps is the Steps verifier at the start of a stream.
func NewSteps() *Steps { return &Steps{nodes: make(map[string]*stepNode)} }

type stepEv struct {
	E       string  `json:"e"`
	Node    string  `json:"node"`
	K       uint64  `json:"k"`
	Key     string  `json:"key"`
	Value   any     `json:"value"`
	Kind    string  `json:"kind"`
	Term    uint64  `json:"term"`
	VoteT   uint64  `json:"voteTerm"`
	VoteFor string  `json:"voteFor"`
	Snap    uint64  `json:"snapIndex"`
	From    uint64  `json:"from"`
	To      uint64  `json:"to"`
	Commit  *uint64 `json:"commit"`
	Applied *uint64 `json:"applied"`
	Index   uint64  `json:"index"`
}

func (s *Steps) Line(line []byte) (bool, string) {
	var ev stepEv
	if err := json.Unmarshal(line, &ev); err != nil {
		return false, "steps: " + err.Error()
	}
	n := s.nodes[ev.Node]
	if n == nil {
		n = &stepNode{}
		s.nodes[ev.Node] = n
	}
	fail := func(f string, a ...any) (bool, string) {
		return false, fmt.Sprintf("steps: k=%d node %s: ", ev.K, ev.Node) + fmt.Sprintf(f, a...)
	}
	switch ev.E {
	case "boot":
		n.term, n.voteTerm, n.voteFor, n.cand = ev.Term, ev.VoteT, ev.VoteFor, ev.VoteFor
		n.snap, n.applied, n.installing = ev.Snap, ev.Snap, 0
	case "stable.set":
		switch ev.Key {
		case "CurrentTerm":
			t, _ := ev.Value.(float64)
			if uint64(t) < n.term {
				return fail("current term %d after %d", uint64(t), n.term)
			}
			n.term = uint64(t)
		case "LastVoteCand":
			n.cand, _ = ev.Value.(string)
		case "LastVoteTerm":
			t, _ := ev.Value.(float64)
			if uint64(t) < n.voteTerm {
				return fail("vote term %d after %d", uint64(t), n.voteTerm)
			}
			if uint64(t) == n.voteTerm && n.voteFor != n.cand {
				return fail("second vote in term %d: %q after %q", uint64(t), n.cand, n.voteFor)
			}
			n.voteTerm, n.voteFor = uint64(t), n.cand
		}
	case "log.delete":
		if ev.Commit != nil && ev.Applied != nil {
			if !(ev.From <= n.snap || (ev.From > *ev.Commit && ev.From > *ev.Applied)) {
				return fail("truncates from %d with commit %d, applied %d", ev.From, *ev.Commit, *ev.Applied)
			}
		}
	case "snap.store":
		if ev.Kind == "install" {
			if !(ev.Index > n.applied && ev.Index > n.snap) {
				return fail("installs snapshot %d with applied %d, snapshot %d", ev.Index, n.applied, n.snap)
			}
			n.installing, n.snap = ev.Index, ev.Index
		} else if ev.Index > n.snap {
			n.snap = ev.Index
		}
	case "rpc.reply":
		if ev.Kind == "snapshot" && n.installing > 0 {
			if n.installing > n.applied {
				n.applied = n.installing
			}
			n.installing = 0
		}
	case "fsm.apply":
		if ev.Commit != nil {
			if ev.Index <= n.applied {
				return fail("applies %d after %d", ev.Index, n.applied)
			}
			if ev.Index > *ev.Commit {
				return fail("applies %d beyond commit %d", ev.Index, *ev.Commit)
			}
			n.applied = ev.Index
		}
	}
	return true, ""
}

// All is the Verifier that runs each of vs in turn, stopping at the first that rejects.
type All []Verifier

func (vs All) Line(line []byte) (bool, string) {
	for _, v := range vs {
		if ok, msg := v.Line(line); !ok {
			return false, msg
		}
	}
	return true, ""
}

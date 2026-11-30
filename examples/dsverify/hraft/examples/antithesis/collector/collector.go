// Package collector is the collector machine's report service (issue #68, design note §3, Option
// B): every server's tracer (package tracer) sends it each report, numbered (node, gen, seq), and
// waits for its answer. The collector takes the reports into one stream, in the order it accepts
// them, under one lock, and runs the checker (package check, the Go transcription of
// HashicorpRaft.tla + RaftBinding.tla) on each as it is taken:
//
//   - a report of a node that is not a server of the deployment is refused (an error: its sender
//     resends);
//   - a report of a generation older than the node's latest is dropped: a message the node's
//     previous incarnation had in flight when it crashed can arrive after the new incarnation's
//     boot (its write was never made: the tracer makes a write only once its report is
//     acknowledged, and the binding's undo covers the one announced write it did not make);
//   - a node's reports of one generation are accepted strictly in sequence: a report already
//     accepted (a resend, after a lost answer) is acknowledged and dropped; a newer generation
//     starts at its boot, seq 1; a report out of sequence (a gap, or a new generation not
//     starting at its boot), which no tracer sends, is refused;
//   - a report that would take the stream past the checker's bounds (a number of magnitude 2^61
//     or more, or the stream's weight, one plus each report's entries plus two, reaching 2^61:
//     check's Stream.Bounded) is refused, and so is every report after it: the stream stops
//     there, and every node waits, resending (no run comes near: each report is a network round
//     trip);
//   - an accepted report is passed to the checker (Checker.Next); if the checker reaches a
//     verdict (REJECTED or VIOLATED), the collector panics: the run fails.
//
// Each accepted event is also passed to the Dump, if one is set (the runner's: the stream as
// Antithesis's ndjson, for TLC; none in the verified program).
package collector

import (
	"errors"
	"sync"

	"github.com/hashicorp/raft/examples/antithesis/check"
	"github.com/hashicorp/raft/examples/antithesis/tracer"
)

// A Dump is told each accepted event, with its node's generation and sequence number and its
// index in the stream (from 1).
type Dump interface {
	Event(ev *check.Event, gen uint64, seq uint64, k uint64)
}

// node is what the collector knows of one node: its latest generation and the last report
// accepted in it.
type node struct {
	gen uint64
	seq uint64
}

// Collector is the collector's net/rpc receiver (registered as "Collector").
type Collector struct {
	mu *sync.Mutex
	// nodes[i] is server i+1's.
	nodes []node
	// k is the number of reports accepted, weight the stream's weight so far (1 plus each
	// report's check.Event weight), full whether a report was refused for the bounds.
	k      uint64
	weight uint64
	full   bool
	c      *check.Checker
	dump   Dump
}

// errRefused is the answer to a report the collector does not take (its sender resends it; a
// function, not a package variable: the package has none).
func errRefused() error { return errors.New("collector: report refused") }

// Bound is the checker's bound on the stream's numbers and weight (check's numBound, 2^61).
const Bound uint64 = 1 << 61

// New is the collector of n servers, checking with the checker of cfg.
func New(n uint64, cfg *check.Config, dump Dump) *Collector {
	return &Collector{mu: new(sync.Mutex), nodes: make([]node, n), k: 0, weight: 1, full: false,
		c: check.NewChecker(cfg), dump: dump}
}

// numOk: x within the checker's bound, either sign.
func numOk(x int) bool {
	return -int(Bound) < x && x < int(Bound)
}

func entriesOk(es []check.Entry) bool {
	for _, e := range es {
		if !numOk(e.Term) {
			return false
		}
	}
	return true
}

// numsOk is check's Event.NumsOk: every number of ev within the bound.
func numsOk(ev *check.Event) bool {
	q := &ev.Req
	return numOk(ev.Term) && numOk(ev.VoteTerm) && numOk(ev.LastIndex) && numOk(ev.LastTerm) &&
		numOk(ev.SnapIndex) && numOk(ev.SnapTerm) && numOk(ev.FirstIndex) && numOk(ev.Value.Int) &&
		numOk(ev.First) && entriesOk(ev.Entries) && numOk(ev.From) && numOk(ev.To) &&
		numOk(ev.Resp.Term) && numOk(ev.Commit) && numOk(ev.Index) && numOk(ev.Entry.Term) &&
		numOk(q.Term) && numOk(q.LastLogIndex) && numOk(q.LastLogTerm) && numOk(q.PrevLogIndex) &&
		numOk(q.PrevLogTerm) && entriesOk(q.Entries) && numOk(q.Commit) && numOk(q.Index) &&
		numOk(q.LastTerm)
}

// fits says whether ev can be taken within the bounds: its numbers, and the stream's weight with
// its own (its entries and its request's, plus two) added; if so, the weight is added.
func (s *Collector) fits(ev *check.Event) bool {
	if s.full || !numsOk(ev) {
		return false
	}
	w := uint64(len(ev.Entries)) + uint64(len(ev.Req.Entries)) + 2
	if Bound-s.weight <= w {
		return false
	}
	s.weight = s.weight + w
	return true
}

// Report takes one report (tracer.Sender's call).
func (s *Collector) Report(r *tracer.Report, ack *tracer.Ack) error {
	s.mu.Lock()
	if r.Node < 1 || uint64(len(s.nodes)) < r.Node {
		s.mu.Unlock()
		return errRefused()
	}
	n := &s.nodes[r.Node-1]
	if r.Gen < n.gen || (r.Gen == n.gen && r.Seq <= n.seq) {
		// stale, or a resend of a report already taken
		ack.Accepted = false
		s.mu.Unlock()
		return nil
	}
	inSeq := (r.Gen == n.gen && r.Seq == n.seq+1) || (r.Gen > n.gen && r.Seq == 1)
	if !inSeq || !s.fits(&r.Ev) {
		if inSeq {
			s.full = true
		}
		s.mu.Unlock()
		return errRefused()
	}
	n.gen = r.Gen
	n.seq = r.Seq
	s.k = s.k + 1
	ev := new(check.Event)
	*ev = r.Ev
	if s.dump != nil {
		s.dump.Event(ev, r.Gen, r.Seq, s.k)
	}
	s.c.Next(ev)
	if s.c.Done {
		panic("collector: the checker stops: the stream is not a behaviour of the model")
	}
	ack.Accepted = true
	s.mu.Unlock()
	return nil
}

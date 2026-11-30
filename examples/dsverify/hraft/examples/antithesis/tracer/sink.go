// Package tracer reports a hashicorp raft server's steps at the interfaces raft is given (its
// stores, its state machine, its transport and its observer hook) to the collector machine, as
// Antithesis's server does (antithesis-fm/server/wrap.go, "W" below; issue #68, design note §4):
// the same events, with the same fields, so that the collector's stream is read by their TLC
// checker (spec/RaftBinding.tla) unchanged. Nothing here needs code inside raft, or a change to
// the kit's packages.
//
// The differences from W are the architecture's (design note §3, Option B):
//
//   - Reports go to a collector on another machine over net/rpc (Sender), numbered (node, gen,
//     seq), each acknowledged before raft goes on, resent until acknowledged (the collector
//     deduplicates). gen is the server's start count, kept durably in its directory; it is the
//     stream's `boot` field (W's is the process's start time).
//   - No goroutine ids. The take/install kind of a stored snapshot is known from the state
//     machine's snapshot marking the sink in its Persist (a snapshot raft takes itself), and the
//     wrappers wait for Attach (instead of W's await) through a channel: the transport and the
//     state machine always, the stores for every write but the ones NewRaft makes itself
//     (Tracer.preAttach).
//   - Node and peer names are the checker's: kit server ID "k" is "raftk" (Name).
package tracer

import (
	"encoding/json"
	"fmt"
	"sync"
)

// Report is one step, as the tracer sends it to the collector: the node (its checker name), its
// generation (start count), the report's number in the generation (1, the boot, first) and the
// event (a JSON object: "e" and the event's fields).
type Report struct {
	Node string
	Gen  uint64
	Seq  uint64
	Ev   []byte
}

// Ack is the collector's answer to a report: whether it was taken into the stream now (false for
// a duplicate, or a report of an older generation than the node's latest).
type Ack struct {
	Accepted bool
}

// A Sender delivers one report to the collector, returning only once the collector has
// acknowledged it.
type Sender interface {
	Send(r *Report)
}

// Sink orders a node's reports and delivers them one at a time (W's tracekit.Sink). All methods
// are safe for concurrent use.
type Sink struct {
	mu   sync.Mutex
	node string
	gen  uint64
	seq  uint64
	out  Sender
}

// NewSink is the sink of node's generation gen, delivering through out.
func NewSink(node string, gen uint64, out Sender) *Sink {
	return &Sink{node: node, gen: gen, out: out}
}

// Emit reports one step; it returns once the collector has it.
func (s *Sink) Emit(msg string, kv ...any) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.emit(msg, kv)
}

// Do announces a step and then performs it, as one unit with respect to every other report of
// the node: for durable writes (announced, acknowledged, then made).
func (s *Sink) Do(fn func() error, msg string, kv ...any) error {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.emit(msg, kv)
	return fn()
}

func (s *Sink) emit(msg string, kv []any) {
	ev := map[string]any{"e": msg}
	for i := 0; i+1 < len(kv); i += 2 {
		ev[fmt.Sprint(kv[i])] = kv[i+1]
	}
	data, err := json.Marshal(ev)
	if err != nil {
		panic(fmt.Errorf("tracer: cannot encode %q: %v", msg, err))
	}
	s.seq++
	s.out.Send(&Report{Node: s.node, Gen: s.gen, Seq: s.seq, Ev: data})
}

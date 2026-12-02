// Package tracer reports a hashicorp raft server's steps at the interfaces raft is given (its
// stores, its state machine, its transport and its observer hook) to the collector machine, as
// Antithesis's server does (antithesis-fm/server/wrap.go, "W" below; issue #68, design note §4):
// the same events, with the same fields (events.go), typed (check.Event: the collector checks
// them as they arrive; written as W's JSON lines only for TLC, by the runner's dump). Nothing
// here needs code inside raft, or a change to the driver's packages.
//
// The differences from W are the architecture's (design note §3, Option B):
//
//   - Reports go to a collector on another machine over net/rpc (Sender), numbered (node, gen,
//     seq), each acknowledged before raft goes on, resent until acknowledged (the collector
//     deduplicates). gen is the server's start count (1 for a server that never restarts, kept
//     durably in its directory by one that does); it is the stream's `boot` field (W's is the
//     process's start time).
//   - No goroutine ids. The take/install kind of a stored snapshot is known from the state
//     machine's snapshot marking the sink in its Persist (a snapshot raft takes itself), and the
//     wrappers wait for Attach (instead of W's await) through a channel: the transport (its
//     delivery and every outgoing call) and the state machine always, the stores for every write
//     but the ones NewRaft makes itself (beforeWrite); and every report point reports the node's
//     role first (syncRole, under the role lock: a role change raft made before the observer was
//     registered is reported before anything that depends on it; and a reply raft has given is
//     reported before the role, race S) and a TimeoutNow's receive is reported with its reply
//     (W reports it at the transport, before raft takes it: race S2).
//   - Node and peer names are the checker's: driver server ID "k" is "raftk" (Name).
//   - The code is in Goose's subset (it is translated and verified, #68 H2): no maps, no
//     reflection, no text encoding.
package tracer

import (
	"sync"

	"github.com/hashicorp/raft/examples/antithesis/check"
)

// Report is one step, as the tracer sends it to the collector: the node (its raft server ID, 1 to
// the number of servers), its generation (start count), the report's number in the generation (1,
// the boot, first) and the event (its node field the checker's name of the node).
type Report struct {
	Node uint64
	Gen  uint64
	Seq  uint64
	Ev   check.Event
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
	mu   *sync.Mutex
	id   uint64
	name string
	gen  uint64
	seq  uint64
	out  Sender
}

// NewSink is the sink of server id's generation gen, delivering through out.
func NewSink(id uint64, name string, gen uint64, out Sender) *Sink {
	return &Sink{mu: new(sync.Mutex), id: id, name: name, gen: gen, seq: 0, out: out}
}

// Emit reports one step; it returns once the collector has it.
func (s *Sink) Emit(ev *check.Event) {
	s.mu.Lock()
	s.emit(ev)
	s.mu.Unlock()
}

// Begin announces a step that the caller then performs before End, as one unit with respect to
// every other report of the node: for durable writes (announced, acknowledged, then made).
func (s *Sink) Begin(ev *check.Event) {
	s.mu.Lock()
	s.emit(ev)
}

// End ends what Begin began.
func (s *Sink) End() {
	s.mu.Unlock()
}

func (s *Sink) emit(ev *check.Event) {
	ev.Has = ev.Has | check.FNode
	ev.Node = s.name
	s.seq = s.seq + 1
	s.out.Send(&Report{Node: s.id, Gen: s.gen, Seq: s.seq, Ev: *ev})
}

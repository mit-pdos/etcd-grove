package tracer

import (
	"io"

	"github.com/hashicorp/raft"
)

// tracedFSM is a raft.FSM and nothing more (W's): not a raft.BatchingFSM or a
// raft.ConfigurationStore (the kit's service.Store is one: hidden here), so raft calls Apply once
// per command entry, in order, and never passes it a configuration entry.
type tracedFSM struct {
	inner raft.FSM
	t     *Tracer
}

// FSM wraps raft's state machine.
func (t *Tracer) FSM(f raft.FSM) raft.FSM { return tracedFSM{f, t} }

func (f tracedFSM) Apply(l *raft.Log) interface{} {
	f.t.await()
	// Raft applies on a goroutine of its own, after its main loop has moved the commit index;
	// the commit index is reported too (W's).
	f.t.sink.Emit("fsm.apply", "index", l.Index, "entry", entryOf(l), "commit", f.t.r.CommitIndex())
	return f.inner.Apply(l)
}

// Snapshot is the state machine's, wrapped so that its Persist marks the sink as a take.
func (f tracedFSM) Snapshot() (raft.FSMSnapshot, error) {
	f.t.await()
	s, err := f.inner.Snapshot()
	if err != nil {
		return nil, err
	}
	return tracedFSMSnapshot{s}, nil
}

// Restore is not reported (W's). NewRaft calls it (restoreSnapshot) before Attach: it does not
// wait.
func (f tracedFSM) Restore(r io.ReadCloser) error { return f.inner.Restore(r) }

// tracedFSMSnapshot is a snapshot raft took of the state machine: raft persists it into a sink
// of the snapshot store it took it for (takeSnapshot), which Persist marks as a take before the
// state machine writes and closes it.
type tracedFSMSnapshot struct {
	inner raft.FSMSnapshot
}

func (s tracedFSMSnapshot) Persist(sink raft.SnapshotSink) error {
	if k, ok := sink.(*tracedSink); ok {
		k.take = true
	}
	return s.inner.Persist(sink)
}

func (s tracedFSMSnapshot) Release() { s.inner.Release() }

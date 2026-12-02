package tracer

import (
	"io"

	"github.com/hashicorp/raft"
	"github.com/hashicorp/raft/examples/hraftnet/service"
)

// tracedFSM is a raft.FSM and nothing more (W's): not a raft.BatchingFSM or a
// raft.ConfigurationStore (the driver's service.Store is one: hidden here), so raft calls Apply once
// per command entry, in order, and never passes it a configuration entry.
type tracedFSM struct {
	inner *service.Store
	t     *Tracer
}

// FSM wraps raft's state machine.
func (t *Tracer) FSM(f *service.Store) raft.FSM { return &tracedFSM{inner: f, t: t} }

func (f *tracedFSM) Apply(l *raft.Log) interface{} {
	f.t.await()
	f.t.syncRole()
	// Raft applies on a goroutine of its own, after its main loop has moved the commit index;
	// the commit index is reported too (W's).
	f.t.sink.Emit(evApply(l.Index, entryOf(l), f.t.r.CommitIndex()))
	return f.inner.Apply(l)
}

// Snapshot is the state machine's. (With ScopeSnapshots off the snapshot store refuses to make
// one, so none is persisted.)
func (f *tracedFSM) Snapshot() (raft.FSMSnapshot, error) { return f.inner.Snapshot() }

// Restore is not reported (W's). NewRaft calls it (restoreSnapshot) before Attach: it does not
// wait.
func (f *tracedFSM) Restore(r io.ReadCloser) error { return f.inner.Restore(r) }

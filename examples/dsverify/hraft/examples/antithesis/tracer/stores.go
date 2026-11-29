package tracer

import (
	"github.com/hashicorp/raft"
)

// beforeWrite is what every durable write does first: wait for Attach (unless the write is one
// NewRaft makes itself, pre), then report the reply of the request in flight if raft has given
// it, and the node's role (W's flushReply and syncRole).
//
// NewRaft makes two kinds of writes before it returns, on its own goroutine: the current term,
// written back as read (setCurrentTerm(currentTerm): the boot's term), and the crash recovery's
// discard of a log a snapshot replaced (DeleteRange). Those must go through (Attach comes after
// NewRaft). Every other write comes from a goroutine NewRaft started, and waits: before Attach,
// a role change would not be reported (the observer is registered by Attach).
func (t *Tracer) beforeWrite(pre bool) {
	if !pre {
		t.await()
	}
	t.flushReply()
	t.syncRole()
}

// ---- stable store: every write is announced before it is made.

type tracedStable struct {
	raft.StableStore
	t *Tracer
}

// Stable wraps raft's stable store.
func (t *Tracer) Stable(s raft.StableStore) raft.StableStore { return tracedStable{s, t} }

func (s tracedStable) Set(key, val []byte) error {
	s.t.beforeWrite(false)
	return s.t.sink.Do(func() error { return s.StableStore.Set(key, val) },
		"stable.set", "key", string(key), "value", Name(string(val)))
}

func (s tracedStable) SetUint64(key []byte, val uint64) error {
	pre := s.t.raftOrNil() == nil && string(key) == "CurrentTerm" && val == s.t.bootTerm
	s.t.beforeWrite(pre)
	return s.t.sink.Do(func() error { return s.StableStore.SetUint64(key, val) },
		"stable.set", "key", string(key), "value", val)
}

// ---- log store. (The wrapper is a raft.LogStore and nothing more: the disk's
// CommitTrackingLogStore is hidden, which RestoreCommittedLogs = false does not use.)

type tracedLogs struct {
	raft.LogStore
	t *Tracer
}

// Logs wraps raft's log store.
func (t *Tracer) Logs(s raft.LogStore) raft.LogStore { return tracedLogs{s, t} }

func (s tracedLogs) StoreLog(l *raft.Log) error { return s.StoreLogs([]*raft.Log{l}) }

func (s tracedLogs) StoreLogs(logs []*raft.Log) error {
	if len(logs) == 0 {
		return s.LogStore.StoreLogs(logs)
	}
	s.t.beforeWrite(false)
	return s.t.sink.Do(func() error { return s.LogStore.StoreLogs(logs) },
		"log.store", "first", logs[0].Index, "entries", entriesOf(logs))
}

func (s tracedLogs) DeleteRange(min, max uint64) error {
	s.t.beforeWrite(s.t.raftOrNil() == nil)
	first, _ := s.LogStore.FirstIndex()
	kv := []any{"from", min, "to", max, "first", first}
	// When the end of the log is deleted, say how far the node has committed and applied (W's).
	if r := s.t.raftOrNil(); r != nil {
		if last, err := s.LogStore.LastIndex(); err == nil && max >= last {
			kv = append(kv, "commit", r.CommitIndex(), "applied", r.AppliedIndex())
		}
	}
	return s.t.sink.Do(func() error { return s.LogStore.DeleteRange(min, max) }, "log.delete", kv...)
}

// ---- snapshot store: a snapshot is announced before it is made durable.

type tracedSnaps struct {
	raft.SnapshotStore
	t *Tracer
}

// Snaps wraps raft's snapshot store.
func (t *Tracer) Snaps(s raft.SnapshotStore) raft.SnapshotStore { return tracedSnaps{s, t} }

func (s tracedSnaps) Create(version raft.SnapshotVersion, index, term uint64, configuration raft.Configuration,
	configurationIndex uint64, trans raft.Transport) (raft.SnapshotSink, error) {
	sink, err := s.SnapshotStore.Create(version, index, term, configuration, configurationIndex, trans)
	if err != nil {
		return nil, err
	}
	return &tracedSink{SnapshotSink: sink, t: s.t, index: index, term: term}, nil
}

// tracedSink reports the snapshot when it is first closed, which is what makes it the node's
// newest. Its kind is take if the state machine's snapshot marked it (tracedFSMSnapshot.Persist:
// raft persists a snapshot it takes itself through the state machine), install otherwise (raft
// copies a snapshot it was sent into the sink, then closes it).
type tracedSink struct {
	raft.SnapshotSink
	t           *Tracer
	index, term uint64
	// take and closed are set on the goroutine that writes the snapshot (raft's snapshot
	// goroutine for a take, its main loop for an install), before Close.
	take   bool
	closed bool
}

func (k *tracedSink) Close() error {
	// The state machine's Persist closes the sink and raft closes it again.
	if k.closed {
		return k.SnapshotSink.Close()
	}
	k.closed = true
	kind := "install"
	if k.take {
		kind = "take"
	}
	k.t.beforeWrite(false)
	commit := k.t.commitIndex()
	return k.t.sink.Do(func() error { return k.SnapshotSink.Close() },
		"snap.store", "index", k.index, "term", k.term, "kind", kind, "commit", commit)
}

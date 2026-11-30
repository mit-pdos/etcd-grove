package tracer

import (
	"errors"
	"io"

	"github.com/hashicorp/raft"
	"github.com/hashicorp/raft/examples/antithesis/check"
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
	inner raft.StableStore
	t     *Tracer
}

// Stable wraps raft's stable store.
func (t *Tracer) Stable(s raft.StableStore) raft.StableStore { return &tracedStable{inner: s, t: t} }

func (s *tracedStable) Get(key []byte) ([]byte, error) { return s.inner.Get(key) }

func (s *tracedStable) GetUint64(key []byte) (uint64, error) { return s.inner.GetUint64(key) }

func (s *tracedStable) Set(key, val []byte) error {
	s.t.beforeWrite(false)
	s.t.sink.Begin(evStableSetS(string(key), Name(string(val))))
	err := s.inner.Set(key, val)
	s.t.sink.End()
	return err
}

func (s *tracedStable) SetUint64(key []byte, val uint64) error {
	pre := s.t.raftOrNil() == nil && string(key) == "CurrentTerm" && val == s.t.bootTerm
	s.t.beforeWrite(pre)
	s.t.sink.Begin(evStableSetU(string(key), val))
	err := s.inner.SetUint64(key, val)
	s.t.sink.End()
	return err
}

// ---- log store. (The wrapper is a raft.LogStore and nothing more: a CommitTrackingLogStore
// inside is hidden, which RestoreCommittedLogs = false does not use.)

type tracedLogs struct {
	inner raft.LogStore
	t     *Tracer
}

// Logs wraps raft's log store.
func (t *Tracer) Logs(s raft.LogStore) raft.LogStore { return &tracedLogs{inner: s, t: t} }

func (s *tracedLogs) FirstIndex() (uint64, error) { return s.inner.FirstIndex() }

func (s *tracedLogs) LastIndex() (uint64, error) { return s.inner.LastIndex() }

func (s *tracedLogs) GetLog(index uint64, log *raft.Log) error { return s.inner.GetLog(index, log) }

func (s *tracedLogs) StoreLog(l *raft.Log) error { return s.StoreLogs([]*raft.Log{l}) }

func (s *tracedLogs) StoreLogs(logs []*raft.Log) error {
	if len(logs) == 0 {
		return s.inner.StoreLogs(logs)
	}
	s.t.beforeWrite(false)
	s.t.sink.Begin(evLogStore(logs[0].Index, entriesOf(logs)))
	err := s.inner.StoreLogs(logs)
	s.t.sink.End()
	return err
}

func (s *tracedLogs) DeleteRange(min, max uint64) error {
	s.t.beforeWrite(s.t.raftOrNil() == nil)
	first, _ := s.inner.FirstIndex()
	ev := evLogDelete(min, max, first)
	// When the end of the log is deleted, say how far the node has committed (W's; W's applied
	// is not read by the binding).
	r := s.t.raftOrNil()
	if r != nil {
		last, err := s.inner.LastIndex()
		if err == nil && max >= last {
			ev.Has = ev.Has | check.FCommit
			ev.Commit = int(r.CommitIndex())
		}
	}
	s.t.sink.Begin(ev)
	err := s.inner.DeleteRange(min, max)
	s.t.sink.End()
	return err
}

// ---- the snapshot store of stage H2: none is ever made (ScopeSnapshots).

// errNoSnapshots is what NoSnapshots' Create and Open return (a function, not a package variable:
// the package has none).
func errNoSnapshots() error { return errors.New("tracer: no snapshots in this scope") }

// noSnapshots is a raft.SnapshotStore that holds no snapshot and refuses to make one, so that no
// snapshot is ever taken or installed (raft's takeSnapshot and installSnapshot fail at Create,
// and its sendLatestSnapshot finds none to send).
type noSnapshots struct{}

// NoSnapshots is H2's snapshot store.
func NoSnapshots() raft.SnapshotStore { return &noSnapshots{} }

func (s *noSnapshots) Create(version raft.SnapshotVersion, index, term uint64, configuration raft.Configuration,
	configurationIndex uint64, trans raft.Transport) (raft.SnapshotSink, error) {
	return nil, errNoSnapshots()
}

func (s *noSnapshots) List() ([]*raft.SnapshotMeta, error) { return []*raft.SnapshotMeta{}, nil }

func (s *noSnapshots) Open(id string) (*raft.SnapshotMeta, io.ReadCloser, error) {
	return nil, nil, errNoSnapshots()
}

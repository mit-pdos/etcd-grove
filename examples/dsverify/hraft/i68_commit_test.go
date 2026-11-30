// The fork's follower-commit tests of #68 (notes/dsv-hraft.md, "The follower commit index can move
// back"): go test -run TestI68 . TestI68CommitIndexRegresses failed before Antithesis's patch R5 (the
// commit index only moves forward); TestI68R5FollowerCommit is their R5 reproducer.

package raft

import (
	"io"
	"testing"
	"time"
)

type recFSM chan string

func (f recFSM) Apply(l *Log) interface{}         { f <- string(l.Data); return nil }
func (f recFSM) Snapshot() (FSMSnapshot, error) { return nil, io.EOF }
func (f recFSM) Restore(rc io.ReadCloser) error { return rc.Close() }

func i68Follower(t *testing.T) (*Raft, *stubTransport, recFSM) {
	conf := DefaultConfig()
	conf.LocalID = "f"
	conf.HeartbeatTimeout, conf.ElectionTimeout = time.Minute, time.Minute
	conf.LeaderLeaseTimeout = time.Minute
	store, snaps := NewInmemStore(), NewInmemSnapshotStore()
	trans := &stubTransport{ch: make(chan RPC)}
	servers := Configuration{Servers: []Server{{Voter, "f", "addr1"}, {Voter, "l", "l"}, {Voter, "g", "g"}}}
	if err := BootstrapCluster(conf, store, store, snaps, trans, servers); err != nil {
		t.Fatal(err)
	}
	fsm := make(recFSM, 8)
	r, err := NewRaft(conf, fsm, store, store, snaps, trans)
	if err != nil {
		t.Fatal(err)
	}
	return r, trans, fsm
}

func i68Send(t *testing.T, r *Raft, trans *stubTransport, term, prev, prevTerm, commit uint64, entries ...*Log) {
	t.Helper()
	req := &AppendEntriesRequest{
		RPCHeader: RPCHeader{ProtocolVersion: r.config().ProtocolVersion, ID: []byte("l"), Addr: []byte("l")},
		Term:      term, PrevLogEntry: prev, PrevLogTerm: prevTerm, Entries: entries, LeaderCommitIndex: commit,
	}
	ch := make(chan RPCResponse, 1)
	trans.ch <- RPC{Command: req, RespChan: ch}
	resp := (<-ch).Response.(*AppendEntriesResponse)
	if !resp.Success {
		t.Fatalf("append in term %d prev %d: not accepted", term, prev)
	}
}

// R5 (the artifact's reproducer, ported to the fork's stub transport): passes on the fork (fix 39e0c82, then their R5).
func TestI68R5FollowerCommit(t *testing.T) {
	r, trans, fsm := i68Follower(t)
	defer r.Shutdown()
	i68Send(t, r, trans, 2, 1, 1, 1, &Log{Index: 2, Term: 2, Type: LogCommand, Data: []byte("stale")})
	i68Send(t, r, trans, 3, 1, 1, 2)
	if c := r.CommitIndex(); c != 1 {
		t.Errorf("commit index %d after a request covering index 1", c)
	}
	i68Send(t, r, trans, 3, 1, 1, 2, &Log{Index: 2, Term: 3, Type: LogCommand, Data: []byte("leader")})
	if c := r.CommitIndex(); c != 2 {
		t.Errorf("commit index %d, want 2", c)
	}
	select {
	case got := <-fsm:
		if got != "leader" {
			t.Errorf("FSM handed %q at index 2", got)
		}
	case <-time.After(5 * time.Second):
		t.Error("nothing applied")
	}
}

// The fork's R5 fix lacks R5's "only forward": a reordered request of the same term whose
// covered prefix ends below the follower's commit index moves the commit index back.
func TestI68CommitIndexRegresses(t *testing.T) {
	r, trans, fsm := i68Follower(t)
	defer r.Shutdown()
	i68Send(t, r, trans, 3, 1, 1, 2, &Log{Index: 2, Term: 3, Type: LogCommand, Data: []byte("a")},
		&Log{Index: 3, Term: 3, Type: LogCommand, Data: []byte("b")})
	<-fsm
	if c := r.CommitIndex(); c != 2 {
		t.Fatalf("commit %d, want 2", c)
	}
	// a late request of term 3 built when the leader's log ended at 1 (prev 1, no entries), its
	// commit index read after index 3 committed
	i68Send(t, r, trans, 3, 1, 1, 3)
	if c := r.CommitIndex(); c < 2 {
		t.Errorf("commit index moved back from 2 to %d", c)
	}
}

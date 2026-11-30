// A server restarted over a snapshot whose log store is empty (after an InstallSnapshot discarded its log) re-applies
// the configuration entries of a delayed AppendEntries that its snapshot covers. Its latest configuration rolls back to
// an old one, and it can then be elected, and commit, with servers that are not a majority of the current voters.
//
// Server F (real raft); the test plays the others: A (leader of term 2), B, and X.
//
//  1. A's log: 1 (term 1) {A, X} (bootstrap); 2 (term 2) {A, X, F} (AddVoter F); 3 (term 2) {A, X, F, B} (AddVoter
//     B); 4 (term 2) voters {A, F, B}, X a non-voter (DemoteVoter X). F joined with an empty log, so A's first
//     AppendEntries to it has prev = 0 and entries 1-2; that message is delayed in the network.
//  2. A sends F a snapshot at (4, 2) with the configuration at 4. F's log does not hold (4, 2), so F discards it.
//  3. F restarts. NewRaft restores the snapshot but sets lastLog from the (empty) log store.
//  4. A's delayed AppendEntries arrives. prev = 0 is not checked, entries 1-2 are past lastLog, so F stores them and
//     processConfigurationLogEntry re-applies them: F's latest configuration becomes {A, X, F}.
//  5. F hears nothing more from A and campaigns among {A, X, F}. X, a non-voter with no leader and the same log, grants
//     (requestVote checks that the candidate is a voter in X's configuration, which F is, not that X is one).
//
// F becomes leader with the votes of F and X and commits with them, though the voters are {A, F, B}: A and B, a
// majority, can elect A without F's entries. The test fails if F becomes leader.
package repro

import (
	"bytes"
	"errors"
	"io"
	"sync"
	"testing"
	"time"

	"github.com/hashicorp/raft"
)

type fsm struct{}

func (f *fsm) Apply(*raft.Log) interface{}         { return nil }
func (f *fsm) Snapshot() (raft.FSMSnapshot, error) { return nil, errors.New("no") }
func (f *fsm) Restore(r io.ReadCloser) error       { _, err := io.ReadAll(r); _ = r.Close(); return err }

var errUnreachable = errors.New("peer unreachable")

// trans is F's transport. Requests to A and B are lost. X answers as a server whose log ends at (4, 2), like F's,
// and that has no leader.
type trans struct {
	consumer chan raft.RPC
	mu       sync.Mutex
	xLast    uint64 // X's last log index
}

func (t *trans) Consumer() <-chan raft.RPC                                { return t.consumer }
func (t *trans) LocalAddr() raft.ServerAddress                            { return "F" }
func (t *trans) SetHeartbeatHandler(cb func(raft.RPC))                    {}
func (t *trans) EncodePeer(id raft.ServerID, a raft.ServerAddress) []byte { return []byte(a) }
func (t *trans) DecodePeer(b []byte) raft.ServerAddress                   { return raft.ServerAddress(b) }
func (t *trans) AppendEntriesPipeline(raft.ServerID, raft.ServerAddress) (raft.AppendPipeline, error) {
	return nil, raft.ErrPipelineReplicationNotSupported
}
func (t *trans) AppendEntries(_ raft.ServerID, to raft.ServerAddress, req *raft.AppendEntriesRequest,
	resp *raft.AppendEntriesResponse) error {
	if to != "X" {
		return errUnreachable
	}
	t.mu.Lock()
	defer t.mu.Unlock()
	if req.PrevLogEntry > t.xLast {
		*resp = raft.AppendEntriesResponse{Term: req.Term, LastLog: t.xLast}
		return nil
	}
	if n := req.PrevLogEntry + uint64(len(req.Entries)); n > t.xLast {
		t.xLast = n
	}
	*resp = raft.AppendEntriesResponse{Term: req.Term, LastLog: t.xLast, Success: true}
	return nil
}
func (t *trans) RequestPreVote(_ raft.ServerID, to raft.ServerAddress, req *raft.RequestPreVoteRequest,
	resp *raft.RequestPreVoteResponse) error {
	if to != "X" {
		return errUnreachable
	}
	*resp = raft.RequestPreVoteResponse{Term: req.Term - 1, Granted: req.LastLogTerm >= 2 && req.LastLogIndex >= 4}
	return nil
}
func (t *trans) RequestVote(_ raft.ServerID, to raft.ServerAddress, req *raft.RequestVoteRequest,
	resp *raft.RequestVoteResponse) error {
	if to != "X" {
		return errUnreachable
	}
	*resp = raft.RequestVoteResponse{Term: req.Term, Granted: req.LastLogTerm >= 2 && req.LastLogIndex >= 4}
	return nil
}
func (t *trans) InstallSnapshot(raft.ServerID, raft.ServerAddress, *raft.InstallSnapshotRequest,
	*raft.InstallSnapshotResponse, io.Reader) error {
	return errUnreachable
}
func (t *trans) TimeoutNow(raft.ServerID, raft.ServerAddress, *raft.TimeoutNowRequest, *raft.TimeoutNowResponse) error {
	return errUnreachable
}

// deliver hands F an RPC from A and waits for F's answer.
func deliver(t *testing.T, tr *trans, cmd interface{}, data io.Reader) raft.RPCResponse {
	resp := make(chan raft.RPCResponse, 1)
	tr.consumer <- raft.RPC{Command: cmd, Reader: data, RespChan: resp}
	select {
	case r := <-resp:
		return r
	case <-time.After(5 * time.Second):
		t.Fatal("F did not respond")
	}
	return raft.RPCResponse{}
}

func config(voters []string, nonvoters ...string) raft.Configuration {
	c := raft.Configuration{}
	for _, s := range voters {
		c.Servers = append(c.Servers, raft.Server{Suffrage: raft.Voter, ID: raft.ServerID(s), Address: raft.ServerAddress(s)})
	}
	for _, s := range nonvoters {
		c.Servers = append(c.Servers, raft.Server{Suffrage: raft.Nonvoter, ID: raft.ServerID(s), Address: raft.ServerAddress(s)})
	}
	return c
}

func TestRestartOverSnapshotWithEmptyLogElectsWithoutMajority(t *testing.T) {
	conf := raft.DefaultConfig()
	conf.LocalID = "F"
	conf.HeartbeatTimeout = 500 * time.Millisecond
	conf.ElectionTimeout = 500 * time.Millisecond
	conf.LeaderLeaseTimeout = 500 * time.Millisecond
	logs, stable, snaps := raft.NewInmemStore(), raft.NewInmemStore(), raft.NewInmemSnapshotStore()
	c1 := config([]string{"A", "X"})
	c2 := config([]string{"A", "X", "F"})
	c4 := config([]string{"A", "F", "B"}, "X")

	// F joins with an empty log
	tr := &trans{consumer: make(chan raft.RPC), xLast: 4}
	r, err := raft.NewRaft(conf, &fsm{}, logs, stable, snaps, tr)
	if err != nil {
		t.Fatal(err)
	}

	// 2. A's snapshot at (4, 2), with the configuration at 4: voters {A, F, B}, X a non-voter
	hdrA := raft.RPCHeader{ProtocolVersion: raft.ProtocolVersionMax, ID: []byte("A"), Addr: []byte("A")}
	snap := []byte("state after entries 1-4")
	rr := deliver(t, tr, &raft.InstallSnapshotRequest{RPCHeader: hdrA, SnapshotVersion: raft.SnapshotVersionMax,
		Term: 2, Leader: []byte("A"), LastLogIndex: 4, LastLogTerm: 2, Configuration: raft.EncodeConfiguration(c4),
		ConfigurationIndex: 4, Size: int64(len(snap))}, bytes.NewReader(snap))
	if is, ok := rr.Response.(*raft.InstallSnapshotResponse); rr.Error != nil || !ok || !is.Success {
		t.Fatalf("F did not install A's snapshot: %v %+v", rr.Error, rr.Response)
	}
	if err := r.Shutdown().Error(); err != nil {
		t.Fatal(err)
	}

	// 3. F restarts from the same stores
	tr2 := &trans{consumer: make(chan raft.RPC), xLast: 4}
	r2, err := raft.NewRaft(conf, &fsm{}, logs, stable, snaps, tr2)
	if err != nil {
		t.Fatal(err)
	}
	defer r2.Shutdown()

	// 4. A's delayed AppendEntries of term 2: prev = 0, entries 1 and 2
	rr = deliver(t, tr2, &raft.AppendEntriesRequest{RPCHeader: hdrA, Term: 2, Leader: []byte("A"),
		Entries: []*raft.Log{
			{Index: 1, Term: 1, Type: raft.LogConfiguration, Data: raft.EncodeConfiguration(c1)},
			{Index: 2, Term: 2, Type: raft.LogConfiguration, Data: raft.EncodeConfiguration(c2)},
		}, LeaderCommitIndex: 2}, nil)
	if rr.Error != nil {
		t.Fatal(rr.Error)
	}
	t.Logf("F's latest configuration after the delayed AppendEntries: %v", r2.GetConfiguration().Configuration().Servers)

	// 5. F hears nothing more from A; X is the only server it reaches
	deadline := time.Now().Add(5 * time.Second)
	for r2.State() != raft.Leader {
		if time.Now().After(deadline) {
			return // F was not elected: it cannot reach a majority of {A, F, B}
		}
		time.Sleep(10 * time.Millisecond)
	}
	err = r2.Apply([]byte("x"), time.Second).Error()
	t.Errorf("F was elected leader of term %d with only its own vote and X's, though the voters are {A, F, B} and X "+
		"is a non-voter; F then committed x (Apply returned %v) with only F and X storing it, so A and B, a majority, "+
		"can elect A without x", r2.CurrentTerm(), err)
}

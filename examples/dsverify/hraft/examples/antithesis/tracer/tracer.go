package tracer

// The events and their fields (W's, unchanged):
//
//	boot         term, voteTerm, voteFor, firstIndex, lastIndex, lastTerm, snapIndex, snapTerm
//	stable.set   key, value                                     (before the write)
//	log.store    first, entries                                 (before the write)
//	log.delete   from, to, first[, commit, applied]             (before the write)
//	snap.store   index, term, kind, commit                      (before the snapshot is made durable;
//	                                                            kind is take or install)
//	role         role
//	rpc.send     kind, peer, req
//	rpc.recv     kind, src, req                                 (append, timeoutnow and snapshot requests)
//	rpc.reply    kind, src, req, resp, commit                   (timeoutnow: no resp fields, no commit)
//	rpc.return   kind, peer, req, resp                          (before raft acts on the reply)
//	rpc.fail     kind, peer, req
//	fsm.apply    index, entry, commit                           (before the state machine applies it)
//
// kind is append, heartbeat, vote, prevote, timeoutnow or snapshot.

import (
	"encoding/hex"
	"strings"
	"sync"

	"github.com/hashicorp/raft"
)

// Name is the checker's name of kit server ID id ("k" is "raftk"), "" for "" (the model's Nil).
func Name(id string) string {
	if id == "" {
		return ""
	}
	return "raft" + id
}

// Tracer holds what the wrappers share.
type Tracer struct {
	sink *Sink

	// attached is closed by Attach, once r is set.
	attached chan struct{}
	r        *raft.Raft
	// bootTerm is the term Boot reported: NewRaft writes it back (setCurrentTerm) before Attach.
	bootTerm uint64

	roleMu   sync.Mutex
	lastRole string

	// The request raft is handling, if any (W's): its reply is reported by whichever comes
	// first, the transport's delivering goroutine or the node's next report point (flushReply),
	// so that it is reported in the state raft answered in.
	replyMu sync.Mutex
	flight  *inFlight
}

// inFlight is a request handed to raft whose reply has not been reported.
type inFlight struct {
	rpc raft.RPC                // as the transport delivered it
	in  chan raft.RPCResponse   // where raft puts its answer
	out chan<- raft.RPCResponse // where the transport expects it
}

// New is a tracer reporting through sink.
func New(sink *Sink) *Tracer {
	return &Tracer{sink: sink, attached: make(chan struct{})}
}

// raftOrNil is the attached *Raft, or nil before Attach.
func (t *Tracer) raftOrNil() *raft.Raft {
	select {
	case <-t.attached:
		return t.r
	default:
		return nil
	}
}

// await returns once Attach has run.
func (t *Tracer) await() { <-t.attached }

// Attach is called with the *Raft as soon as NewRaft returns: it registers the role observer and
// releases the wrappers waiting for it.
func (t *Tracer) Attach(r *raft.Raft) {
	t.lastRole = "follower"
	// Raft announces a change of role from the goroutine that makes it, before that goroutine
	// goes on (W's comment): the role reported is the one announced.
	r.RegisterObserver(raft.NewObserver(nil, false, func(o *raft.Observation) bool {
		if st, ok := o.Data.(raft.RaftState); ok {
			// A reply raft has given is reported before the change: the node answered in the
			// role it had.
			t.flushReply()
			t.reportRole(strings.ToLower(st.String()))
		}
		return false
	}))
	t.r = r
	close(t.attached)
	t.syncRole()
}

// flushReply reports the reply of the request in flight if raft has answered it, and passes the
// answer on. It reports whether there is no longer a request in flight.
func (t *Tracer) flushReply() bool {
	t.replyMu.Lock()
	defer t.replyMu.Unlock()
	f := t.flight
	if f == nil {
		return true
	}
	select {
	case resp := <-f.in:
		t.reportReply(f.rpc, resp)
		f.out <- resp
		t.flight = nil
		return true
	default:
		return false
	}
}

func (t *Tracer) commitIndex() uint64 {
	if r := t.raftOrNil(); r != nil {
		return r.CommitIndex()
	}
	return 0
}

func (t *Tracer) reportReply(rpc raft.RPC, resp raft.RPCResponse) {
	commit := t.commitIndex()
	switch req := rpc.Command.(type) {
	case *raft.AppendEntriesRequest:
		if a, ok := resp.Response.(*raft.AppendEntriesResponse); ok && resp.Error == nil {
			t.sink.Emit("rpc.reply", "kind", "append", "src", Name(string(req.ID)), "req", appendReq(req),
				"resp", map[string]any{"term": a.Term, "success": a.Success, "lastLog": a.LastLog},
				"commit", commit)
		}
	case *raft.RequestVoteRequest:
		if v, ok := resp.Response.(*raft.RequestVoteResponse); ok && resp.Error == nil {
			t.sink.Emit("rpc.reply", "kind", "vote", "src", Name(string(req.ID)), "req", voteReq(req),
				"resp", map[string]any{"term": v.Term, "granted": v.Granted}, "commit", commit)
		}
	case *raft.RequestPreVoteRequest:
		if v, ok := resp.Response.(*raft.RequestPreVoteResponse); ok && resp.Error == nil {
			t.sink.Emit("rpc.reply", "kind", "prevote", "src", Name(string(req.ID)), "req", preVoteReq(req),
				"resp", map[string]any{"term": v.Term, "granted": v.Granted}, "commit", commit)
		}
	case *raft.TimeoutNowRequest:
		if _, ok := resp.Response.(*raft.TimeoutNowResponse); ok && resp.Error == nil {
			t.sink.Emit("rpc.reply", "kind", "timeoutnow", "src", Name(string(req.ID)), "req", map[string]any{})
		}
	case *raft.InstallSnapshotRequest:
		if v, ok := resp.Response.(*raft.InstallSnapshotResponse); ok && resp.Error == nil {
			t.sink.Emit("rpc.reply", "kind", "snapshot", "src", Name(string(req.ID)), "req", snapReq(req),
				"resp", map[string]any{"term": v.Term, "success": v.Success}, "commit", commit)
		}
	}
}

// reportRole reports a role if it is not the one last reported.
func (t *Tracer) reportRole(role string) {
	t.roleMu.Lock()
	defer t.roleMu.Unlock()
	if role != t.lastRole {
		t.lastRole = role
		t.sink.Emit("role", "role", role)
	}
}

// syncRole reports the node's role as it is now (before a write: W's).
func (t *Tracer) syncRole() {
	if r := t.raftOrNil(); r != nil {
		t.reportRole(strings.ToLower(r.State().String()))
	}
}

func entryOf(l *raft.Log) map[string]any {
	e := map[string]any{"term": l.Term, "type": strings.ToLower(strings.TrimPrefix(l.Type.String(), "Log")), "value": ""}
	switch l.Type {
	case raft.LogCommand:
		e["type"], e["value"] = "command", hex.EncodeToString(l.Data)
	case raft.LogNoop:
		e["type"] = "noop"
	case raft.LogBarrier:
		e["type"] = "barrier"
	case raft.LogConfiguration:
		e["type"] = "config"
	}
	return e
}

func entriesOf(logs []*raft.Log) []map[string]any {
	out := make([]map[string]any, 0, len(logs))
	for _, l := range logs {
		out = append(out, entryOf(l))
	}
	return out
}

func appendReq(a *raft.AppendEntriesRequest) map[string]any {
	return map[string]any{
		"term": a.Term, "prevLogIndex": a.PrevLogEntry, "prevLogTerm": a.PrevLogTerm,
		"entries": entriesOf(a.Entries), "commit": a.LeaderCommitIndex,
	}
}

func voteReq(v *raft.RequestVoteRequest) map[string]any {
	return map[string]any{"term": v.Term, "lastLogIndex": v.LastLogIndex, "lastLogTerm": v.LastLogTerm,
		"transfer": v.LeadershipTransfer}
}

func snapReq(a *raft.InstallSnapshotRequest) map[string]any {
	return map[string]any{"term": a.Term, "index": a.LastLogIndex, "lastTerm": a.LastLogTerm}
}

func preVoteReq(v *raft.RequestPreVoteRequest) map[string]any {
	return map[string]any{"term": v.Term, "lastLogIndex": v.LastLogIndex, "lastLogTerm": v.LastLogTerm}
}

// isHeartbeat is the sender's test for a heartbeat (W's, and the transport's on the receiving
// side; the kind matters only to the report).
func isHeartbeat(a *raft.AppendEntriesRequest) bool {
	return a.Term != 0 && a.PrevLogEntry == 0 && a.PrevLogTerm == 0 && len(a.Entries) == 0 && a.LeaderCommitIndex == 0
}

// ---- startup.

// Boot reports what the node recovered from its stores (before NewRaft).
func (t *Tracer) Boot(stable raft.StableStore, logs raft.LogStore, snaps raft.SnapshotStore) {
	term, _ := stable.GetUint64([]byte("CurrentTerm"))
	voteTerm, _ := stable.GetUint64([]byte("LastVoteTerm"))
	voteFor, _ := stable.Get([]byte("LastVoteCand"))
	first, _ := logs.FirstIndex()
	last, _ := logs.LastIndex()
	var snapIndex, snapTerm uint64
	if list, err := snaps.List(); err == nil && len(list) > 0 {
		snapIndex, snapTerm = list[0].Index, list[0].Term
	}
	var lastTerm uint64
	if last > 0 {
		var l raft.Log
		if err := logs.GetLog(last, &l); err == nil {
			lastTerm = l.Term
		}
	}
	t.bootTerm = term
	t.sink.Emit("boot", "term", term, "voteTerm", voteTerm, "voteFor", Name(string(voteFor)),
		"firstIndex", first, "lastIndex", last, "lastTerm", lastTerm, "snapIndex", snapIndex, "snapTerm", snapTerm)
}

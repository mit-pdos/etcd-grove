package tracer

import (
	"sync"

	"github.com/hashicorp/raft"
	"github.com/hashicorp/raft/examples/antithesis/check"
)

// Tracer holds what the wrappers share.
type Tracer struct {
	sink *Sink

	// attached is closed by Attach, once r is set.
	attached chan struct{}
	r        *raft.Raft
	// bootTerm is the term Boot reported: NewRaft writes it back (setCurrentTerm) before Attach.
	bootTerm uint64

	roleMu   *sync.Mutex
	lastRole string

	// The request raft is handling, if any (W's): its reply is reported by whichever comes
	// first, the transport's delivering goroutine or the node's next report point (flushReply),
	// so that it is reported in the state raft answered in.
	replyMu *sync.Mutex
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
	return &Tracer{sink: sink, attached: make(chan struct{}), r: nil, bootTerm: 0,
		roleMu: new(sync.Mutex), lastRole: "follower", replyMu: new(sync.Mutex), flight: nil}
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

// observe is the role observer's filter (Attach registers it): raft announces a change of role
// from the goroutine that makes it, before that goroutine goes on (W's comment), so the role
// reported is the one announced; a reply raft has given is reported before the change (the node
// answered in the role it had). It keeps no observation.
func (t *Tracer) observe(o *raft.Observation) bool {
	st, ok := o.Data.(raft.RaftState)
	if ok {
		t.flushReply()
		t.reportRole(roleName(st))
	}
	return false
}

// Attach is called with the *Raft as soon as NewRaft returns: it registers the role observer and
// releases the wrappers waiting for it.
func (t *Tracer) Attach(r *raft.Raft) {
	r.RegisterObserver(raft.NewObserver(nil, false, func(o *raft.Observation) bool { return t.observe(o) }))
	t.r = r
	close(t.attached)
	t.syncRole()
}

// roleName is the report's name of a role (W's: the state's name in lower case).
func roleName(st raft.RaftState) string {
	if st == raft.Follower {
		return "follower"
	}
	if st == raft.Candidate {
		return "candidate"
	}
	if st == raft.Leader {
		return "leader"
	}
	if st == raft.Shutdown {
		return "shutdown"
	}
	return "unknown"
}

// flushReply reports the reply of the request in flight if raft has answered it, and passes the
// answer on. It reports whether there is no longer a request in flight.
func (t *Tracer) flushReply() bool {
	t.replyMu.Lock()
	f := t.flight
	if f == nil {
		t.replyMu.Unlock()
		return true
	}
	select {
	case resp := <-f.in:
		t.reportReply(f.rpc, resp)
		f.out <- resp
		t.flight = nil
		t.replyMu.Unlock()
		return true
	default:
		t.replyMu.Unlock()
		return false
	}
}

func (t *Tracer) commitIndex() uint64 {
	r := t.raftOrNil()
	if r != nil {
		return r.CommitIndex()
	}
	return 0
}

// reportReply reports raft's reply to a request the transport delivered (append and timeoutnow
// requests, and the votes; a timeoutnow's receive too; a reply with an error, or to a snapshot request, which H2's transport
// never hands raft, is not reported).
func (t *Tracer) reportReply(rpc raft.RPC, resp raft.RPCResponse) {
	if resp.Error != nil {
		return
	}
	commit := t.commitIndex()
	switch req := rpc.Command.(type) {
	case *raft.AppendEntriesRequest:
		a, ok := resp.Response.(*raft.AppendEntriesResponse)
		if ok {
			t.sink.Emit(evReply("append", Name(string(req.ID)), appendReq(req), appendResp(a), commit))
		}
	case *raft.RequestVoteRequest:
		v, ok := resp.Response.(*raft.RequestVoteResponse)
		if ok {
			t.sink.Emit(evReply("vote", Name(string(req.ID)), voteReq(req), voteResp(v.Term, v.Granted), commit))
		}
	case *raft.RequestPreVoteRequest:
		v, ok := resp.Response.(*raft.RequestPreVoteResponse)
		if ok {
			t.sink.Emit(evReply("prevote", Name(string(req.ID)), preVoteReq(req), voteResp(v.Term, v.Granted), commit))
		}
	case *raft.TimeoutNowRequest:
		// A TimeoutNow's receive is reported here, with its reply (under replyMu), not when the
		// transport hands it to raft (deliverOne): reported there, a candidacy of the node's own
		// before raft takes the request would be read as the TimeoutNow's (race S2).
		_, ok := resp.Response.(*raft.TimeoutNowResponse)
		if ok {
			src := Name(string(req.ID))
			t.sink.Emit(evRecv("timeoutnow", src, check.Req{}))
			t.sink.Emit(evReplyTN(src))
		}
	}
}

// reportRole reports a role if it is not the one last reported.
func (t *Tracer) reportRole(role string) {
	t.roleMu.Lock()
	if role != t.lastRole {
		t.lastRole = role
		t.sink.Emit(evRole(role))
	}
	t.roleMu.Unlock()
}

// syncRole reports the node's role as it is now (before a write or a send: W's). The role is
// read under roleMu, so that a change the observer reports meanwhile is not followed by a stale
// one; then, still under roleMu, the reply of the request in flight is reported if raft has
// given it (flushReply), and only then the role. syncRole runs on goroutines other than raft's
// main one (the outgoing calls', the state machine's): a role read there was stored after every
// answer main gave in the old role, and such an answer (a TimeoutNow's, which makes the node a
// transfer candidate in the binding) must be reported before the change (notes/hraft-antithesis-
// h2-refinement.md, race S). Flushing before the read would not do: main can answer and change
// the role between the two. Lock order: roleMu, then replyMu (flushReply takes no roleMu).
func (t *Tracer) syncRole() {
	r := t.raftOrNil()
	if r != nil {
		t.roleMu.Lock()
		role := roleName(r.State())
		t.flushReply()
		if role != t.lastRole {
			t.lastRole = role
			t.sink.Emit(evRole(role))
		}
		t.roleMu.Unlock()
	}
}

// ---- startup.

// Boot reports what the node recovered from its stores (before NewRaft): its term and vote, and
// its log's first and last index and last term (no snapshot: ScopeSnapshots).
func (t *Tracer) Boot(stable raft.StableStore, logs raft.LogStore) {
	term, _ := stable.GetUint64([]byte("CurrentTerm"))
	voteTerm, _ := stable.GetUint64([]byte("LastVoteTerm"))
	voteFor, _ := stable.Get([]byte("LastVoteCand"))
	first, _ := logs.FirstIndex()
	last, _ := logs.LastIndex()
	lastTerm := uint64(0)
	if last > 0 {
		l := new(raft.Log)
		if err := logs.GetLog(last, l); err == nil {
			lastTerm = l.Term
		}
	}
	t.bootTerm = term
	t.sink.Emit(evBoot(term, voteTerm, Name(string(voteFor)), first, last, lastTerm))
}

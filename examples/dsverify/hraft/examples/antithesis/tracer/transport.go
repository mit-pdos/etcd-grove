package tracer

import (
	"errors"
	"io"
	"time"

	"github.com/hashicorp/raft"
	"github.com/hashicorp/raft/examples/antithesis/check"
	"github.com/hashicorp/raft/examples/hraftnet/rpctransport"
)

// ScopePipeline: stage H2's transport offers raft no pipeline (AppendEntriesPipeline refuses, so
// raft's replicator sends every AppendEntries with a call of its own and waits for its answer);
// pipeline.go's wrapper is for a later stage (notes/hraft-antithesis-plan.md, H2).
const ScopePipeline = false

// errRefused is the answer to a snapshot request with ScopeSnapshots off (none is ever sent).
func errRefused() error { return errors.New("tracer: not in this scope") }

// tracedTransport is a raft.Transport and a raft.WithPreVote, nothing more. Its consumer hands
// raft one request at a time (deliver), and SetHeartbeatHandler is not passed on, so that
// heartbeats come through the consumer too (W's serial mode: the binding cannot explain a
// heartbeat answered on the transport's fast path, design note §2; the kit's transport hands a
// heartbeat to the consumer when no handler is set).
type tracedTransport struct {
	inner    *rpctransport.Transport
	t        *Tracer
	consumer chan raft.RPC
}

// Transport wraps raft's transport; its consumer starts delivering once Attach has run.
func (t *Tracer) Transport(inner *rpctransport.Transport) raft.Transport {
	tt := &tracedTransport{inner: inner, t: t, consumer: make(chan raft.RPC)}
	go tt.deliver()
	return tt
}

func (tt *tracedTransport) Consumer() <-chan raft.RPC          { return tt.consumer }
func (tt *tracedTransport) LocalAddr() raft.ServerAddress      { return tt.inner.LocalAddr() }
func (tt *tracedTransport) SetHeartbeatHandler(func(raft.RPC)) {}
func (tt *tracedTransport) EncodePeer(id raft.ServerID, addr raft.ServerAddress) []byte {
	return tt.inner.EncodePeer(id, addr)
}
func (tt *tracedTransport) DecodePeer(b []byte) raft.ServerAddress { return tt.inner.DecodePeer(b) }

// deliver hands raft one request at a time and reports raft's reply before the reply leaves,
// before the next request goes in, and before the node's next report point (flushReply). A
// snapshot request is refused at once (ScopeSnapshots).
func (tt *tracedTransport) deliver() {
	tt.t.await()
	in := tt.inner.Consumer()
	for {
		rpc := <-in
		tt.deliverOne(rpc)
	}
}

// deliverOne is deliver's step for one request.
func (tt *tracedTransport) deliverOne(rpc raft.RPC) {
	_, isSnap := rpc.Command.(*raft.InstallSnapshotRequest)
	if isSnap && !ScopeSnapshots {
		rpc.RespChan <- raft.RPCResponse{Response: nil, Error: errRefused()}
		return
	}
	f := &inFlight{rpc: rpc, in: make(chan raft.RPCResponse, 1), out: rpc.RespChan}
	handed := raft.RPC{Command: rpc.Command, Reader: rpc.Reader, RespChan: f.in}
	tt.t.syncRole()
	switch req := rpc.Command.(type) {
	case *raft.AppendEntriesRequest:
		tt.t.sink.Emit(evRecv("append", Name(string(req.ID)), appendReq(req)))
	case *raft.TimeoutNowRequest:
		tt.t.sink.Emit(evRecv("timeoutnow", Name(string(req.ID)), check.Req{}))
	}
	tt.t.replyMu.Lock()
	tt.t.flight = f
	tt.t.replyMu.Unlock()
	tt.consumer <- handed
	for !tt.t.flushReply() {
		time.Sleep(200 * time.Microsecond)
	}
}

// beforeSend is what every outgoing call does first: wait for Attach (raft may become a candidate
// on its own goroutine before the role observer is registered: its sends must not be reported
// before the role is), then report the node's role (W's syncRole).
func (t *Tracer) beforeSend() {
	t.await()
	t.syncRole()
}

func (tt *tracedTransport) AppendEntries(id raft.ServerID, target raft.ServerAddress,
	args *raft.AppendEntriesRequest, resp *raft.AppendEntriesResponse) error {
	tt.t.beforeSend()
	kind := "append"
	if isHeartbeat(args) {
		kind = "heartbeat"
	}
	peer := Name(string(id))
	req := appendReq(args)
	tt.t.sink.Emit(evSend(kind, peer, req))
	if err := tt.inner.AppendEntries(id, target, args, resp); err != nil {
		tt.t.sink.Emit(evFail(kind, peer, req))
		return err
	}
	tt.t.sink.Emit(evReturn(kind, peer, req, appendResp(resp)))
	return nil
}

func (tt *tracedTransport) RequestVote(id raft.ServerID, target raft.ServerAddress,
	args *raft.RequestVoteRequest, resp *raft.RequestVoteResponse) error {
	tt.t.beforeSend()
	peer := Name(string(id))
	req := voteReq(args)
	tt.t.sink.Emit(evSend("vote", peer, req))
	if err := tt.inner.RequestVote(id, target, args, resp); err != nil {
		tt.t.sink.Emit(evFail("vote", peer, req))
		return err
	}
	tt.t.sink.Emit(evReturn("vote", peer, req, voteResp(resp.Term, resp.Granted)))
	return nil
}

func (tt *tracedTransport) RequestPreVote(id raft.ServerID, target raft.ServerAddress,
	args *raft.RequestPreVoteRequest, resp *raft.RequestPreVoteResponse) error {
	tt.t.beforeSend()
	peer := Name(string(id))
	req := preVoteReq(args)
	tt.t.sink.Emit(evSend("prevote", peer, req))
	if err := tt.inner.RequestPreVote(id, target, args, resp); err != nil {
		tt.t.sink.Emit(evFail("prevote", peer, req))
		return err
	}
	tt.t.sink.Emit(evReturn("prevote", peer, req, voteResp(resp.Term, resp.Granted)))
	return nil
}

func (tt *tracedTransport) TimeoutNow(id raft.ServerID, target raft.ServerAddress,
	args *raft.TimeoutNowRequest, resp *raft.TimeoutNowResponse) error {
	tt.t.beforeSend()
	peer := Name(string(id))
	tt.t.sink.Emit(evSend("timeoutnow", peer, check.Req{}))
	if err := tt.inner.TimeoutNow(id, target, args, resp); err != nil {
		tt.t.sink.Emit(evFail("timeoutnow", peer, check.Req{}))
		return err
	}
	tt.t.sink.Emit(evReturn("timeoutnow", peer, check.Req{}, check.Resp{}))
	return nil
}

// InstallSnapshot sends nothing with ScopeSnapshots off (raft never asks: it has no snapshot to
// send).
func (tt *tracedTransport) InstallSnapshot(id raft.ServerID, target raft.ServerAddress,
	args *raft.InstallSnapshotRequest, resp *raft.InstallSnapshotResponse, data io.Reader) error {
	return errRefused()
}

// AppendEntriesPipeline offers no pipeline with ScopePipeline off: raft then replicates with
// AppendEntries.
func (tt *tracedTransport) AppendEntriesPipeline(id raft.ServerID, target raft.ServerAddress) (raft.AppendPipeline, error) {
	return nil, raft.ErrPipelineReplicationNotSupported
}

package tracer

import (
	"errors"
	"io"
	"sync"
	"time"

	"github.com/hashicorp/raft"
)

// Inner is what the tracer needs of the transport it wraps (the kit's rpctransport.Transport).
type Inner interface {
	raft.Transport
	raft.WithPreVote
}

// tracedTransport is a raft.Transport and a raft.WithPreVote, nothing more. Its consumer hands
// raft one request at a time (deliver), and SetHeartbeatHandler is not passed on, so that
// heartbeats come through the consumer too (W's serial mode: the binding cannot explain a
// heartbeat answered on the transport's fast path, design note §2).
type tracedTransport struct {
	inner    Inner
	t        *Tracer
	consumer chan raft.RPC
}

// Transport wraps raft's transport; its consumer starts delivering once Attach has run.
func (t *Tracer) Transport(inner Inner) raft.Transport {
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
// before the next request goes in, and before the node's next report point (flushReply).
func (tt *tracedTransport) deliver() {
	tt.t.await()
	for rpc := range tt.inner.Consumer() {
		f := &inFlight{rpc: rpc, in: make(chan raft.RPCResponse, 1), out: rpc.RespChan}
		handed := rpc
		handed.RespChan = f.in
		switch req := rpc.Command.(type) {
		case *raft.AppendEntriesRequest:
			tt.t.sink.Emit("rpc.recv", "kind", "append", "src", Name(string(req.ID)), "req", appendReq(req))
		case *raft.TimeoutNowRequest:
			tt.t.sink.Emit("rpc.recv", "kind", "timeoutnow", "src", Name(string(req.ID)), "req", map[string]any{})
		case *raft.InstallSnapshotRequest:
			tt.t.sink.Emit("rpc.recv", "kind", "snapshot", "src", Name(string(req.ID)), "req", snapReq(req))
		}
		tt.t.replyMu.Lock()
		tt.t.flight = f
		tt.t.replyMu.Unlock()
		tt.consumer <- handed
		for !tt.t.flushReply() {
			time.Sleep(200 * time.Microsecond)
		}
	}
}

func appendResp(r *raft.AppendEntriesResponse) map[string]any {
	return map[string]any{"term": r.Term, "success": r.Success, "lastLog": r.LastLog}
}

func (tt *tracedTransport) AppendEntries(id raft.ServerID, target raft.ServerAddress,
	args *raft.AppendEntriesRequest, resp *raft.AppendEntriesResponse) error {
	kind := "append"
	if isHeartbeat(args) {
		kind = "heartbeat"
	}
	peer := Name(string(id))
	req := appendReq(args)
	tt.t.sink.Emit("rpc.send", "kind", kind, "peer", peer, "req", req)
	if err := tt.inner.AppendEntries(id, target, args, resp); err != nil {
		tt.t.sink.Emit("rpc.fail", "kind", kind, "peer", peer, "req", req)
		return err
	}
	tt.t.sink.Emit("rpc.return", "kind", kind, "peer", peer, "req", req, "resp", appendResp(resp))
	return nil
}

func (tt *tracedTransport) RequestVote(id raft.ServerID, target raft.ServerAddress,
	args *raft.RequestVoteRequest, resp *raft.RequestVoteResponse) error {
	peer := Name(string(id))
	req := voteReq(args)
	tt.t.sink.Emit("rpc.send", "kind", "vote", "peer", peer, "req", req)
	if err := tt.inner.RequestVote(id, target, args, resp); err != nil {
		tt.t.sink.Emit("rpc.fail", "kind", "vote", "peer", peer, "req", req)
		return err
	}
	tt.t.sink.Emit("rpc.return", "kind", "vote", "peer", peer, "req", req,
		"resp", map[string]any{"term": resp.Term, "granted": resp.Granted})
	return nil
}

func (tt *tracedTransport) RequestPreVote(id raft.ServerID, target raft.ServerAddress,
	args *raft.RequestPreVoteRequest, resp *raft.RequestPreVoteResponse) error {
	peer := Name(string(id))
	req := preVoteReq(args)
	tt.t.sink.Emit("rpc.send", "kind", "prevote", "peer", peer, "req", req)
	if err := tt.inner.RequestPreVote(id, target, args, resp); err != nil {
		tt.t.sink.Emit("rpc.fail", "kind", "prevote", "peer", peer, "req", req)
		return err
	}
	tt.t.sink.Emit("rpc.return", "kind", "prevote", "peer", peer, "req", req,
		"resp", map[string]any{"term": resp.Term, "granted": resp.Granted})
	return nil
}

func (tt *tracedTransport) TimeoutNow(id raft.ServerID, target raft.ServerAddress,
	args *raft.TimeoutNowRequest, resp *raft.TimeoutNowResponse) error {
	peer := Name(string(id))
	req := map[string]any{}
	tt.t.sink.Emit("rpc.send", "kind", "timeoutnow", "peer", peer, "req", req)
	if err := tt.inner.TimeoutNow(id, target, args, resp); err != nil {
		tt.t.sink.Emit("rpc.fail", "kind", "timeoutnow", "peer", peer, "req", req)
		return err
	}
	tt.t.sink.Emit("rpc.return", "kind", "timeoutnow", "peer", peer, "req", req, "resp", map[string]any{})
	return nil
}

func (tt *tracedTransport) InstallSnapshot(id raft.ServerID, target raft.ServerAddress,
	args *raft.InstallSnapshotRequest, resp *raft.InstallSnapshotResponse, data io.Reader) error {
	peer := Name(string(id))
	req := snapReq(args)
	tt.t.sink.Emit("rpc.send", "kind", "snapshot", "peer", peer, "req", req)
	if err := tt.inner.InstallSnapshot(id, target, args, resp, data); err != nil {
		tt.t.sink.Emit("rpc.fail", "kind", "snapshot", "peer", peer, "req", req)
		return err
	}
	tt.t.sink.Emit("rpc.return", "kind", "snapshot", "peer", peer, "req", req,
		"resp", map[string]any{"term": resp.Term, "success": resp.Success})
	return nil
}

// ---- the pipeline (W's tracedPipeline).

// AppendEntriesPipeline wraps the inner transport's pipeline to id, reporting each request
// before it is queued and each reply before raft is handed it.
func (tt *tracedTransport) AppendEntriesPipeline(id raft.ServerID, target raft.ServerAddress) (raft.AppendPipeline, error) {
	inner, err := tt.inner.AppendEntriesPipeline(id, target)
	if err != nil {
		return nil, err
	}
	p := &tracedPipeline{inner: inner, t: tt.t, peer: Name(string(id)),
		done: make(chan raft.AppendFuture), stop: make(chan struct{})}
	go p.relay()
	return p, nil
}

type tracedPipeline struct {
	inner raft.AppendPipeline
	t     *Tracer
	peer  string
	done  chan raft.AppendFuture
	stop  chan struct{}

	mu     sync.Mutex
	sent   []pipelined // reported as sent, no reply reported; replies come in this order
	closed bool
}

type pipelined struct {
	kind string
	req  map[string]any
}

var errPipelineClosed = errors.New("tracer: pipeline closed")

func (p *tracedPipeline) AppendEntries(args *raft.AppendEntriesRequest, resp *raft.AppendEntriesResponse) (raft.AppendFuture, error) {
	q := pipelined{kind: "append", req: appendReq(args)}
	if isHeartbeat(args) {
		q.kind = "heartbeat"
	}
	p.mu.Lock()
	if p.closed {
		p.mu.Unlock()
		return nil, errPipelineClosed
	}
	p.t.sink.Emit("rpc.send", "kind", q.kind, "peer", p.peer, "req", q.req)
	p.sent = append(p.sent, q)
	p.mu.Unlock()
	f, err := p.inner.AppendEntries(args, resp)
	if err != nil {
		// Not queued for a reply, so it is still the last one.
		p.mu.Lock()
		if n := len(p.sent); n > 0 && !p.closed {
			p.sent = p.sent[:n-1]
			p.t.sink.Emit("rpc.fail", "kind", q.kind, "peer", p.peer, "req", q.req)
		}
		p.mu.Unlock()
		return nil, err
	}
	return f, nil
}

func (p *tracedPipeline) Consumer() <-chan raft.AppendFuture { return p.done }

// relay passes replies on to raft, reporting each first.
func (p *tracedPipeline) relay() {
	for {
		select {
		case f := <-p.inner.Consumer():
			p.mu.Lock()
			if p.closed || len(p.sent) == 0 {
				p.mu.Unlock()
				return
			}
			q := p.sent[0]
			p.sent = p.sent[1:]
			// Raft reads the response whether or not the future has an error; a response that
			// failed to arrive is not a success (W's).
			if resp := f.Response(); f.Error() != nil && !resp.Success {
				p.t.sink.Emit("rpc.fail", "kind", q.kind, "peer", p.peer, "req", q.req)
			} else {
				p.t.sink.Emit("rpc.return", "kind", q.kind, "peer", p.peer, "req", q.req, "resp", appendResp(resp))
			}
			p.mu.Unlock()
			select {
			case p.done <- f:
			case <-p.stop:
				return
			}
		case <-p.stop:
			return
		}
	}
}

// Close is called by the replicator when it leaves pipeline mode: replies to the requests still
// out are not read, and are reported failed.
func (p *tracedPipeline) Close() error {
	p.mu.Lock()
	if !p.closed {
		p.closed = true
		close(p.stop)
		for _, q := range p.sent {
			p.t.sink.Emit("rpc.fail", "kind", q.kind, "peer", p.peer, "req", q.req)
		}
		p.sent = nil
	}
	p.mu.Unlock()
	return p.inner.Close()
}

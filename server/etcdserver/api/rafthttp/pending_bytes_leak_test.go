package rafthttp

import (
	"errors"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"go.etcd.io/etcd/client/pkg/v3/types"
	stats "go.etcd.io/etcd/server/v3/etcdserver/api/v2stats"
	"go.etcd.io/raft/v3/raftpb"
	"google.golang.org/protobuf/proto"
)

// gateWriter blocks every Write until released, then fails it (a connection that hangs, then breaks).
type gateWriter struct {
	release chan struct{}
	entered chan struct{}
	once    sync.Once
}

func (w *gateWriter) Write(p []byte) (int, error) {
	w.once.Do(func() { close(w.entered) })
	<-w.release
	return 0, errors.New("connection broken")
}
func (w *gateWriter) Flush()       {}
func (w *gateWriter) Close() error { return nil }

type okWriter struct{}

func (okWriter) Write(p []byte) (int, error) { return len(p), nil }
func (okWriter) Flush()                      {}
func (okWriter) Close() error                { return nil }

type countingRaft struct {
	fakeRaft
	unreachable atomic.Int64
}

func (r *countingRaft) ReportUnreachable(id uint64) { r.unreachable.Add(1) }

// TestPendingBytesLeakOnConnectionLoss: when the stream's connection breaks, closeUnlocked replaces msgc and the
// messages queued on the old one are dropped, but their sizes are never subtracted from pendingBytes. The counter
// then over-counts for good, and after reconnecting, with nothing queued, peer.send drops messages as if the
// buffer were full.
func TestPendingBytesLeakOnConnectionLoss(t *testing.T) {
	r := &countingRaft{}
	status := newPeerStatus(nil, types.ID(1), types.ID(2))
	cw := startStreamWriter(nil, types.ID(1), types.ID(2), status, &stats.FollowerStats{}, r)
	cw2 := startStreamWriter(nil, types.ID(1), types.ID(2), status, &stats.FollowerStats{}, r)
	defer cw.stop()
	defer cw2.stop()
	p := &peer{localID: types.ID(1), id: types.ID(2), r: r, status: status, writer: cw, msgAppV2Writer: cw2}

	gw := &gateWriter{release: make(chan struct{}), entered: make(chan struct{})}
	cw.attach(&outgoingConn{t: streamTypeMessage, Writer: gw, Flusher: gw, Closer: gw})
	for _, ok := cw.writec(); !ok; _, ok = cw.writec() {
		time.Sleep(time.Millisecond)
	}

	const mb = 1 << 20
	mk := func() *raftpb.Message {
		return &raftpb.Message{Type: raftpb.MsgHeartbeat.Enum(), To: proto.Uint64(2), From: proto.Uint64(1),
			Context: make([]byte, mb)}
	}
	// 50 messages of 1 MiB (under the 50 MiB limit, since run takes the first, blocking on writing it): 49 stay
	// queued.
	for i := 0; i < 50; i++ {
		p.send(mk())
	}
	<-gw.entered
	close(gw.release) // the connection breaks: run closes it, and the 49 queued messages are dropped
	for _, ok := cw.writec(); ok; _, ok = cw.writec() {
		time.Sleep(time.Millisecond)
	}

	// reconnect, with nothing queued
	cw.attach(&outgoingConn{t: streamTypeMessage, Writer: okWriter{}, Flusher: okWriter{}, Closer: okWriter{}})
	for _, ok := cw.writec(); !ok; _, ok = cw.writec() {
		time.Sleep(time.Millisecond)
	}
	if n := atomic.LoadInt64(&cw.pendingBytes); n != 0 {
		t.Errorf("pendingBytes = %d with no message queued, want 0", n)
	}
	before := r.unreachable.Load()
	// 25 MiB, one message at a time, each delivered before the next: never more than 1 MiB pending
	for i := 0; i < 25; i++ {
		p.send(mk())
		for len(cw.msgc) > 0 {
			time.Sleep(time.Millisecond)
		}
	}
	if d := r.unreachable.Load() - before; d != 0 {
		t.Errorf("%d of 25 messages dropped (ReportUnreachable) on an idle, working stream", d)
	}
}

// Copyright 2026 The etcd Authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

package clientv3

import (
	"context"
	"testing"
	"time"

	"go.uber.org/zap"
	"google.golang.org/grpc"
	"google.golang.org/grpc/metadata"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/mvccpb"
	v3rpc "go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
)

// fakeWatchStream is a gRPC watch stream whose server side the test drives: every request the
// client sends goes to reqs, every response on resps is what Recv returns.
type fakeWatchStream struct {
	ctx   context.Context
	reqs  chan *pb.WatchRequest
	resps chan *pb.WatchResponse
}

func (s *fakeWatchStream) Send(r *pb.WatchRequest) error { s.reqs <- r; return nil }
func (s *fakeWatchStream) Recv() (*pb.WatchResponse, error) {
	select {
	case r := <-s.resps:
		return r, nil
	case <-s.ctx.Done():
		return nil, s.ctx.Err()
	}
}
func (s *fakeWatchStream) Header() (metadata.MD, error) { return nil, nil }
func (s *fakeWatchStream) Trailer() metadata.MD         { return nil }
func (s *fakeWatchStream) CloseSend() error             { return nil }
func (s *fakeWatchStream) Context() context.Context     { return s.ctx }
func (s *fakeWatchStream) SendMsg(m any) error          { return nil }
func (s *fakeWatchStream) RecvMsg(m any) error          { return nil }

type fakeWatchClient struct{ s *fakeWatchStream }

func (c *fakeWatchClient) Watch(ctx context.Context, _ ...grpc.CallOption) (grpc.BidiStreamingClient[pb.WatchRequest, pb.WatchResponse], error) {
	c.s.ctx = ctx
	return c.s, nil
}

// TestWatchBufferLimitCompactedClosesChannel: the Watcher contract (watch.go: "the client will
// post a compacted error watch response, and the channel will close") must hold with a buffer
// limit. With MaxWatcherBufferSize = 1, a compacted response buffered while the subscriber is slow
// is published by the backpressure branch of serveSubstream, which does not stop the substream
// as the ordinary send does (`if ws.buf[0].Err() != nil { return }`): a later response (a
// progress notification, which the server broadcasts to every watch on the stream) is published
// after the compaction error, and the channel stays open.
func TestWatchBufferLimitCompactedClosesChannel(t *testing.T) {
	s := &fakeWatchStream{reqs: make(chan *pb.WatchRequest, 16), resps: make(chan *pb.WatchResponse, 16)}
	w := NewWatchFromWatchClient(&fakeWatchClient{s: s}, nil).(*watcher)
	w.lg = zap.NewNop()
	w.maxBufferSize = 1 // what Config.MaxWatcherBufferSize = 1 gives NewWatchFromWatchClient
	defer w.Close()

	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	hdr := func() *pb.ResponseHeader { return &pb.ResponseHeader{Revision: 10} }
	go func() {
		<-s.reqs // the create request
		s.resps <- &pb.WatchResponse{Header: hdr(), WatchId: 0, Created: true}
	}()
	wch := w.Watch(ctx, "k")
	ev := func(rev int64) *pb.WatchResponse {
		return &pb.WatchResponse{Header: hdr(), WatchId: 0, Events: []*mvccpb.Event{{
			Type: mvccpb.Event_PUT, Kv: &mvccpb.KeyValue{Key: []byte("k"), ModRevision: rev}}}}
	}
	// e1 fills outc (capacity 1); the compacted response is buffered (buf = [compacted]).
	s.resps <- ev(5)
	s.resps <- &pb.WatchResponse{Header: hdr(), WatchId: 0, Canceled: true, CompactRevision: 8}
	time.Sleep(200 * time.Millisecond)
	// A progress notification for every watch (RequestProgress's): the buffer is full, so the
	// backpressure branch publishes the compacted response and keeps the substream running.
	s.resps <- &pb.WatchResponse{Header: hdr(), WatchId: InvalidWatchID}
	time.Sleep(200 * time.Millisecond)

	recv := func() (WatchResponse, bool) {
		select {
		case r, ok := <-wch:
			return r, ok
		case <-time.After(2 * time.Second):
			t.Fatal("timed out waiting on the watch channel")
			return WatchResponse{}, false
		}
	}
	if r, ok := recv(); !ok || len(r.Events) != 1 {
		t.Fatalf("first response: %+v, ok=%v; want the event", r, ok)
	}
	if r, ok := recv(); !ok || r.Err() != v3rpc.ErrCompacted {
		t.Fatalf("second response: err=%v, ok=%v; want the compaction error", r.Err(), ok)
	}
	if r, ok := recv(); ok {
		t.Fatalf("after the compaction error the channel must close; got a response: canceled=%v progress=%v err=%v",
			r.Canceled, r.IsProgressNotify(), r.Err())
	}
}

// TestWatchNoBufferLimitCompactedClosesChannel: the same sequence without a limit (the old
// behavior, MaxWatcherBufferSize = 0): the channel closes after the compaction error.
func TestWatchNoBufferLimitCompactedClosesChannel(t *testing.T) {
	s := &fakeWatchStream{reqs: make(chan *pb.WatchRequest, 16), resps: make(chan *pb.WatchResponse, 16)}
	w := NewWatchFromWatchClient(&fakeWatchClient{s: s}, nil).(*watcher)
	w.lg = zap.NewNop()
	defer w.Close()

	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	hdr := func() *pb.ResponseHeader { return &pb.ResponseHeader{Revision: 10} }
	go func() {
		<-s.reqs // the create request
		s.resps <- &pb.WatchResponse{Header: hdr(), WatchId: 0, Created: true}
	}()
	wch := w.Watch(ctx, "k")
	s.resps <- &pb.WatchResponse{Header: hdr(), WatchId: 0, Events: []*mvccpb.Event{{
		Type: mvccpb.Event_PUT, Kv: &mvccpb.KeyValue{Key: []byte("k"), ModRevision: 5}}}}
	s.resps <- &pb.WatchResponse{Header: hdr(), WatchId: 0, Canceled: true, CompactRevision: 8}
	time.Sleep(200 * time.Millisecond)
	s.resps <- &pb.WatchResponse{Header: hdr(), WatchId: InvalidWatchID}
	time.Sleep(200 * time.Millisecond)

	n := 0
	timeout := time.After(2 * time.Second)
	for {
		select {
		case r, ok := <-wch:
			if !ok {
				return
			}
			n++
			if n > 2 {
				t.Fatalf("response after the compaction error: %+v", r)
			}
		case <-timeout:
			t.Fatal("channel not closed after the compaction error")
		}
	}
}

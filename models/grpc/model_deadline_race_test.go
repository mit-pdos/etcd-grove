package grpc

// The model's evidence for its deadline timer (model_transport.go, operateHeaders): a stream whose
// head carries grpc-timeout, after which the client sends nothing, so that the server's timer fires
// and ends the stream while the reader waits for the next frame. Run under the race detector:
// until 2026-12-03 the model armed the timer after `t.stream = s; t.mu.Unlock()` and only then
// stored s.cancel, which the timer's callback (closeStream) and Close load with no synchronization,
// a data race (`-race` reports it; in GooseLang a racy load is stuck, so the Serve axiom was false
// of the translated model for a client that sends grpc-timeout). grpc-go v1.84.0 arms the timer
// under t.mu, its callback waiting on cancelUpdated (internal/transport/http2_server.go:597-617),
// as the model now does.
//
//   cd models/grpc && GOWORK=off go test -race -run TestDeadlineTimerRace .

import (
	"context"
	"io"
	"net"
	"testing"
	"time"
)

func TestDeadlineTimerRace(t *testing.T) {
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer lis.Close()
	for i := 0; i < 3; i++ {
		cli, err := net.Dial("tcp", lis.Addr().String())
		if err != nil {
			t.Fatal(err)
		}
		srv, err := lis.Accept()
		if err != nil {
			t.Fatal(err)
		}
		st := newServerTransport(srv, 1<<20, nil)
		dispatched := make(chan *serverTransportStream, 1)
		handled := make(chan struct{})
		go func() {
			st.HandleStreams(context.Background(), func(s *serverTransportStream) { dispatched <- s })
			close(handled)
		}()
		head := appendHeaderBlock(nil, frameHead, []headerField{
			{Name: ":method", Value: "POST"},
			{Name: ":path", Value: "/race.Svc/Wait"},
			{Name: ":authority", Value: "localhost"},
			{Name: "content-type", Value: "application/grpc"},
			{Name: "grpc-timeout", Value: "20m"},
		})
		if _, err := cli.Write(head); err != nil {
			t.Fatal(err)
		}
		var s *serverTransportStream
		select {
		case s = <-dispatched:
		case <-time.After(5 * time.Second):
			t.Fatalf("stream %d not dispatched", i)
		}
		// The server's timer ends the stream (its callback closes it, then writes the reset).
		cli.SetReadDeadline(time.Now().Add(5 * time.Second))
		want := appendReset(nil, errCodeCancel)
		b := make([]byte, len(want))
		if _, err := io.ReadFull(cli, b); err != nil || string(b) != string(want) {
			t.Fatalf("stream %d: the server wrote %x (%v), want the reset %x", i, b, err, want)
		}
		if got := s.getState(); got != streamDone {
			t.Fatalf("stream %d: state %v after its deadline, want streamDone", i, got)
		}
		if s.ctx.Err() == nil {
			t.Fatalf("stream %d: context not ended after its deadline", i)
		}
		st.Close(errTransportClosing)
		cli.Close()
		<-handled
	}
}

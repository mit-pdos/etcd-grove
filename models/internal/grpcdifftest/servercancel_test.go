package grpcdifftest_test

import (
	"context"
	"io"
	"net"
	"os"
	"sync"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"

	"models.lab/internal/grpcdifftest/svc"
)

// recvErrServer is the echo service whose Bidi handler records the error its Recv ends with.
type recvErrServer struct {
	*svc.Server
	mu      sync.Mutex
	started chan struct{}
	recvErr error
	ended   bool
}

func newRecvErrServer() *recvErrServer {
	return &recvErrServer{Server: svc.New(), started: make(chan struct{})}
}

func (s *recvErrServer) Bidi(stream grpc.BidiStreamingServer[svc.Msg, svc.Msg]) error {
	first := true
	for {
		m, err := stream.Recv()
		if err != nil {
			s.mu.Lock()
			s.recvErr, s.ended = err, true
			s.mu.Unlock()
			if err == io.EOF {
				return nil
			}
			return err
		}
		if err := stream.Send(m); err != nil {
			return err
		}
		if first {
			first = false
			close(s.started)
		}
	}
}

func (s *recvErrServer) end() (error, bool) {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.recvErr, s.ended
}

// serverRecvEnd opens a bidirectional stream through a proxy, exchanges one message, breaks the
// stream's connection with brk and returns the error the handler's Recv ended with.
func serverRecvEnd(t *testing.T, brk func(s *grpc.Server, p *proxy)) error {
	t.Helper()
	srv := newRecvErrServer()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	s := grpc.NewServer()
	svc.RegisterEchoServer(s, srv)
	go s.Serve(l)
	t.Cleanup(s.Stop)
	p := newProxy(t, l.Addr().String())
	_, c := dial(t, p.l.Addr().String())
	st, err := c.Bidi(ctx5(t))
	if err != nil {
		t.Fatal(err)
	}
	if err := st.Send(svc.M(fresh() + " echo 1")); err != nil {
		t.Fatal(err)
	}
	if _, err := st.Recv(); err != nil {
		t.Fatal(err)
	}
	<-srv.started
	// Let the connection go quiet (grpc-go's window updates and pings after the exchange), so that
	// what brk writes is not interleaved with a frame of the client's.
	time.Sleep(100 * time.Millisecond)
	brk(s, p)
	var end error
	eventually(t, "the handler's Recv to end", func() bool {
		e, ok := srv.end()
		end = e
		return ok
	})
	return end
}

// The server stream of a connection that fails is canceled, so that its handler's Recv ends with
// status Canceled "context canceled", as grpc-go v1.84.0's: http2Server.HandleStreams calls Close
// on a read error or a connection-level frame error (internal/transport/http2_server.go:651-677),
// Close cancels every active stream (http2_server.go:1291-1313: s.cancel(), nothing queued), and
// the handler's read returns ContextErr(ctx.Err()) (internal/transport/transport.go:280-296), a
// status error that toRPCErr passes through. Until 2026-12-16 the model ended the stream with a
// connectionError (Unavailable with the connection's error as its message):
// models/grpc/model_transport.go, Close and HandleStreams.

// TestServerRecvAfterCut: the stream's connection is cut (the server reads EOF or a reset).
func TestServerRecvAfterCut(t *testing.T) {
	err := serverRecvEnd(t, func(_ *grpc.Server, p *proxy) { p.cut() })
	wantStatus(t, err, codes.Canceled, "context canceled")
}

// TestServerRecvAfterMalformed: the server reads bytes that are no frame of its protocol (for
// grpc-go, a frame header announcing 16 MiB, over its 16 KiB read limit: ErrFrameTooLarge, a
// connection error; for the model, an unknown frame kind), and the connection stays open.
func TestServerRecvAfterMalformed(t *testing.T) {
	err := serverRecvEnd(t, func(_ *grpc.Server, p *proxy) {
		p.mu.Lock()
		defer p.mu.Unlock()
		// p.conns holds pairs (client side, server side); the model's eager dial makes a connection
		// of its own, closed after its handshake, before the stream's.
		n := 0
		for i := 1; i < len(p.conns); i += 2 {
			if _, err := p.conns[i].Write([]byte{0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01}); err == nil {
				n++
			}
		}
		if n == 0 {
			t.Error("no open connection to write to")
		}
	})
	wantStatus(t, err, codes.Canceled, "context canceled")
}

// TestServerRecvAfterStop: Server.Stop closes the server's transports (ServerTransport.Close).
func TestServerRecvAfterStop(t *testing.T) {
	err := serverRecvEnd(t, func(s *grpc.Server, _ *proxy) { go s.Stop() })
	wantStatus(t, err, codes.Canceled, "context canceled")
}

// firstRecvServer is the echo service whose Bidi handler waits for its stream's cancellation, then
// reports what its first Recv returns (true: a request; false: an error, with the error).
type firstRecvServer struct {
	*svc.Server
	out chan firstRecv
}

type firstRecv struct {
	msg bool
	err error
}

func (s *firstRecvServer) Bidi(stream grpc.BidiStreamingServer[svc.Msg, svc.Msg]) error {
	<-stream.Context().Done()
	_, err := stream.Recv()
	s.out <- firstRecv{msg: err == nil, err: err}
	return err
}

// TestServerRecvCanceledWithQueued: a handler whose stream the client canceled after sending
// requests (they are queued at the server, before the RST_STREAM, when the stream's context is done)
// may see either a queued request or status Canceled "context canceled" from its next Recv: grpc-go
// v1.84.0's recvBufferReader.readMessageHeader selects on ctxDone and the receive buffer, and Go picks
// either ready case (internal/transport/transport.go:280-287). Both outcomes must be reachable.
// Until 2026-12-16 the model always returned the queued requests first. The model makes this choice
// with modelChoose, so it is run with GRPC_MODEL_CHOOSE=random (run.sh); in Go's common choice it
// keeps the queued requests first, one of grpc-go's outcomes.
func TestServerRecvCanceledWithQueued(t *testing.T) {
	if model && os.Getenv("GRPC_MODEL_CHOOSE") != "random" {
		t.Skip("the model's choice; run with GRPC_MODEL_CHOOSE=random")
	}
	srv := &firstRecvServer{Server: svc.New(), out: make(chan firstRecv, 200)}
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	s := grpc.NewServer()
	svc.RegisterEchoServer(s, srv)
	go s.Serve(l)
	t.Cleanup(s.Stop)
	_, c := dial(t, l.Addr().String())
	var msgs, canceled int
	for i := 0; i < 100 && (msgs == 0 || canceled == 0); i++ {
		ctx, cancel := context.WithCancel(ctx5(t))
		st, err := c.Bidi(ctx)
		if err != nil {
			cancel()
			continue // the model may refuse a stream (random choices)
		}
		for j := 0; j < 3; j++ {
			st.Send(svc.M(fresh() + " echo x"))
		}
		// Let the requests reach the server before the RST_STREAM (grpc-go's client drops a
		// stream's unwritten data frames once it is canceled).
		time.Sleep(20 * time.Millisecond)
		cancel()
		var r firstRecv
		select {
		case r = <-srv.out:
		case <-time.After(500 * time.Millisecond):
			continue // the stream was refused or never dispatched
		}
		if r.msg {
			msgs++
		} else {
			wantStatus(t, r.err, codes.Canceled, "context canceled")
			canceled++
		}
	}
	if msgs == 0 || canceled == 0 {
		t.Fatalf("outcomes: %d queued requests, %d Canceled; want both", msgs, canceled)
	}
}

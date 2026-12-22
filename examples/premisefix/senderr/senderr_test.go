package senderr

// The evidence for srvSendErrTy (Proof/google_golang_org/grpc/InvGrpcBase.lean; #101 item 7, approved by
// coordinator-E with this test as its condition, #101 7928462969): every error a server stream's SendMsg
// returns is a *status.Error (google.golang.org/grpc/internal/status.Error), never io.EOF, an
// *errors.errorString or a connectionError. Each reachable way to make SendMsg fail:
//
//   - TestSendErrOverLimit: a message over the server's MaxSendMsgSize (stream.go:1129);
//   - TestSendErrCtxCancelled: the client cancels the stream's context, the handler sends once its
//     context is done (Write's streamContextErr, a contextErr);
//   - TestSendErrConnClosed: the client's connection is closed, the handler sends until it fails
//     (Write's streamContextErr or the transport's connectionError, through toRPCErr);
//   - TestSendErrAfterHandler: a send on the handler's stream after the handler returned (the stream is
//     done: Write's streamContextErr).
//
// The same text, in package grpc_test, runs against the model (what the Serve axiom covers):
// models/grpc/model_senderr_test.go. This copy runs against the real grpc-go v1.84.0.
//
//   cd examples && go test -run TestSendErr ./premisefix/senderr/

import (
	"context"
	"errors"
	"io"
	"net"
	"reflect"
	"runtime"
	"strings"
	"sync"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/status"
)

// rawCodec sends *[]byte messages as they are.
type rawCodec struct{}

func (rawCodec) Marshal(v any) ([]byte, error) { return *(v.(*[]byte)), nil }
func (rawCodec) Unmarshal(data []byte, v any) error {
	*(v.(*[]byte)) = append([]byte(nil), data...)
	return nil
}
func (rawCodec) Name() string { return "senderr-raw" }

// checkStatusErr fails unless err is a non-nil *status.Error of grpc's internal status package.
func checkStatusErr(t *testing.T, what string, err error) {
	t.Helper()
	if err == nil {
		t.Fatalf("%s: SendMsg returned nil, want an error", what)
	}
	if err == io.EOF || errors.Is(err, io.EOF) {
		t.Fatalf("%s: SendMsg returned io.EOF", what)
	}
	ty := reflect.TypeOf(err)
	if ty.Kind() != reflect.Pointer || ty.Elem().Name() != "Error" ||
		!strings.HasSuffix(ty.Elem().PkgPath(), "google.golang.org/grpc/internal/status") {
		t.Fatalf("%s: SendMsg returned %v of type %v, want *status.Error", what, err, ty)
	}
	if _, ok := status.FromError(err); !ok {
		t.Fatalf("%s: status.FromError refuses %v", what, err)
	}
	t.Logf("%s: %T %v", what, err, err)
}

// serve starts a server with the one server-streaming method /senderr.Svc/S whose handler is h, and
// a client connected to it; it returns the client connection and a stop function.
func serve(t *testing.T, h func(ss grpc.ServerStream) error, opts ...grpc.ServerOption) (*grpc.ClientConn, net.Listener, func()) {
	t.Helper()
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	s := grpc.NewServer(append(opts, grpc.ForceServerCodec(rawCodec{}))...)
	s.RegisterService(&grpc.ServiceDesc{
		ServiceName: "senderr.Svc",
		HandlerType: (*any)(nil),
		Streams: []grpc.StreamDesc{{
			StreamName:    "S",
			Handler:       func(_ any, ss grpc.ServerStream) error { return h(ss) },
			ServerStreams: true,
		}},
	}, struct{}{})
	go s.Serve(lis)
	cc, err := grpc.NewClient(lis.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()),
		grpc.WithDefaultCallOptions(grpc.ForceCodec(rawCodec{})))
	if err != nil {
		t.Fatal(err)
	}
	return cc, lis, func() { cc.Close(); s.Stop() }
}

var sDesc = &grpc.StreamDesc{StreamName: "S", ServerStreams: true}

// open opens the stream and sends its one request.
func open(t *testing.T, ctx context.Context, cc *grpc.ClientConn) grpc.ClientStream {
	t.Helper()
	cs, err := cc.NewStream(ctx, sDesc, "/senderr.Svc/S")
	if err != nil {
		t.Fatal(err)
	}
	req := []byte("req")
	if err := cs.SendMsg(&req); err != nil {
		t.Fatal(err)
	}
	if err := cs.CloseSend(); err != nil {
		t.Fatal(err)
	}
	return cs
}

func recvReq(ss grpc.ServerStream) error {
	var req []byte
	return ss.RecvMsg(&req)
}

func wait(t *testing.T, ch chan error) error {
	t.Helper()
	select {
	case err := <-ch:
		return err
	case <-time.After(60 * time.Second):
		buf := make([]byte, 1<<20)
		t.Fatalf("the handler's SendMsg did not return in 60s; goroutines:\n%s", buf[:runtime.Stack(buf, true)])
		return nil
	}
}

func TestSendErrOverLimit(t *testing.T) {
	got := make(chan error, 1)
	cc, _, stop := serve(t, func(ss grpc.ServerStream) error {
		if err := recvReq(ss); err != nil {
			return err
		}
		big := make([]byte, 1024)
		err := ss.SendMsg(&big)
		got <- err
		return err
	}, grpc.MaxSendMsgSize(16))
	defer stop()
	cs := open(t, context.Background(), cc)
	checkStatusErr(t, "over the send limit", wait(t, got))
	var out []byte
	cs.RecvMsg(&out)
}

func TestSendErrCtxCancelled(t *testing.T) {
	got := make(chan error, 1)
	started := make(chan struct{})
	cc, _, stop := serve(t, func(ss grpc.ServerStream) error {
		if err := recvReq(ss); err != nil {
			return err
		}
		close(started)
		<-ss.Context().Done()
		m := []byte("late")
		err := ss.SendMsg(&m)
		got <- err
		return err
	})
	defer stop()
	ctx, cancel := context.WithCancel(context.Background())
	open(t, ctx, cc)
	<-started
	cancel()
	checkStatusErr(t, "cancelled stream context", wait(t, got))
}

func TestSendErrConnClosed(t *testing.T) {
	got := make(chan error, 1)
	started := make(chan struct{})
	cc, _, stop := serve(t, func(ss grpc.ServerStream) error {
		if err := recvReq(ss); err != nil {
			return err
		}
		close(started)
		m := make([]byte, 512)
		for i := 0; i < 1<<20; i++ {
			if err := ss.SendMsg(&m); err != nil {
				got <- err
				return err
			}
		}
		got <- nil
		return nil
	})
	defer stop()
	open(t, context.Background(), cc)
	<-started
	cc.Close() // the client closes its connection; the handler is still sending
	checkStatusErr(t, "closed client connection", wait(t, got))
}

func TestSendErrConnClosedRaw(t *testing.T) {
	// The connection closed under grpc's client (the TCP connection itself), so that the server's
	// write may fail before its reader sees the end of the connection.
	got := make(chan error, 1)
	started := make(chan struct{})
	var mu sync.Mutex
	var conns []net.Conn
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	s := grpc.NewServer(grpc.ForceServerCodec(rawCodec{}))
	s.RegisterService(&grpc.ServiceDesc{
		ServiceName: "senderr.Svc",
		HandlerType: (*any)(nil),
		Streams: []grpc.StreamDesc{{StreamName: "S", ServerStreams: true,
			Handler: func(_ any, ss grpc.ServerStream) error {
				if err := recvReq(ss); err != nil {
					return err
				}
				close(started)
				m := make([]byte, 4096)
				for i := 0; i < 1<<20; i++ {
					if err := ss.SendMsg(&m); err != nil {
						got <- err
						return err
					}
				}
				got <- nil
				return nil
			}}},
	}, struct{}{})
	go s.Serve(lis)
	defer s.Stop()
	cc, err := grpc.NewClient(lis.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()),
		grpc.WithDefaultCallOptions(grpc.ForceCodec(rawCodec{})),
		grpc.WithContextDialer(func(ctx context.Context, addr string) (net.Conn, error) {
			c, err := (&net.Dialer{}).DialContext(ctx, "tcp", addr)
			if err == nil {
				mu.Lock()
				conns = append(conns, c)
				mu.Unlock()
			}
			return c, err
		}))
	if err != nil {
		t.Fatal(err)
	}
	defer cc.Close()
	open(t, context.Background(), cc)
	<-started
	mu.Lock()
	for _, c := range conns { // every connection the client dialed, the stream's among them
		if tc, ok := c.(*net.TCPConn); ok {
			tc.SetLinger(0) // a reset, so that the server's writes fail
		}
		c.Close()
	}
	mu.Unlock()
	checkStatusErr(t, "closed client TCP connection", wait(t, got))
}

func TestSendErrAfterHandler(t *testing.T) {
	streams := make(chan grpc.ServerStream, 1)
	cc, _, stop := serve(t, func(ss grpc.ServerStream) error {
		if err := recvReq(ss); err != nil {
			return err
		}
		streams <- ss
		return nil
	})
	defer stop()
	cs := open(t, context.Background(), cc)
	ss := <-streams
	var out []byte
	if err := cs.RecvMsg(&out); err != io.EOF {
		t.Fatalf("the client's RecvMsg after the handler returned: %v, want io.EOF", err)
	}
	m := []byte("after")
	checkStatusErr(t, "send after the handler returned", ss.SendMsg(&m))
}

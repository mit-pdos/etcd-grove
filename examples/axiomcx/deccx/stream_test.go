package deccx

import (
	"context"
	"fmt"
	"io"
	"net"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/types/known/wrapperspb"
)

// streamPair opens a stream of the shape desc (its ClientStreams and ServerStreams) to a server whose handler is h.
func streamPair(t *testing.T, ctx context.Context, desc grpc.StreamDesc, h grpc.StreamHandler, so []grpc.ServerOption, co ...grpc.CallOption) (grpc.ClientStream, *grpc.ClientConn) {
	t.Helper()
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	s := grpc.NewServer(so...)
	desc.StreamName, desc.Handler = "B", h
	s.RegisterService(&grpc.ServiceDesc{ServiceName: "S", HandlerType: (*any)(nil), Streams: []grpc.StreamDesc{desc}}, struct{}{})
	go s.Serve(lis)
	c, err := grpc.NewClient("passthrough:///"+lis.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { c.Close(); s.Stop() })
	cs, err := c.NewStream(ctx, &desc, "/S/B", co...)
	if err != nil {
		t.Fatal(err)
	}
	return cs, c
}

var bidi = grpc.StreamDesc{ClientStreams: true, ServerStreams: true}

// again receives three times and returns a message the peer never sent, if a receive returns one.
func again(recv func(any) error, first bool, side string) string {
	got := ""
	for j := 0; j < 3; j++ {
		in := new(wrapperspb.StringValue)
		err := recv(in)
		if first {
			fmt.Printf("%s RecvMsg #%d: %q err=%v\n", side, j, in.Value, err)
		}
		if err == nil && in.Value != Msg {
			got = in.Value
		}
	}
	return got
}

// TestServerStreamRecvAgain: the server's stream, received from again after an oversize request, returns
// a message the client never sent (why no receive token is left after a non-EOF error).
func TestServerStreamRecvAgain(t *testing.T) {
	bad, n := 0, 200
	for i := 0; i < n; i++ {
		done := make(chan string, 1)
		cs, _ := streamPair(t, context.Background(), bidi, func(srv any, ss grpc.ServerStream) error {
			done <- again(ss.RecvMsg, i == 0, "server")
			return nil
		}, []grpc.ServerOption{grpc.MaxRecvMsgSize(10)})
		cs.SendMsg(wrapperspb.String(Msg))
		if <-done != "" {
			bad++
		}
	}
	fmt.Printf("server stream: %d of %d received a message never sent\n", bad, n)
	if bad == 0 {
		t.Fatal("never fired")
	}
}

// TestClientStreamRecvAgain: the client's stream likewise, with a receive limit set by a call option.
func TestClientStreamRecvAgain(t *testing.T) {
	bad, n := 0, 200
	for i := 0; i < n; i++ {
		cs, _ := streamPair(t, context.Background(), bidi, func(srv any, ss grpc.ServerStream) error {
			return ss.SendMsg(wrapperspb.String(Msg))
		}, nil, grpc.MaxCallRecvMsgSize(10))
		if again(cs.RecvMsg, i == 0, "client") != "" {
			bad++
		}
	}
	fmt.Printf("client stream: %d of %d received a message never sent\n", bad, n)
	if bad == 0 {
		t.Fatal("never fired")
	}
}

// tally counts what receives after an end of stream return, and fails on a message.
type tally struct {
	t   *testing.T
	eof int
	err map[codes.Code]int
}

// recv receives n times: each must return io.EOF, or a status error, and never a message.
func (c *tally) recv(recv func(any) error, n int) {
	for i := 0; i < n; i++ {
		in := wrapperspb.String("untouched")
		err := recv(in)
		if in.Value != "untouched" {
			c.t.Errorf("a receive after io.EOF wrote %q", in.Value)
		}
		if err == nil {
			c.t.Errorf("a receive after io.EOF succeeded")
			continue
		}
		if err == io.EOF {
			c.eof++
			continue
		}
		if ty := fmt.Sprintf("%T", err); ty != "*status.Error" {
			c.t.Errorf("a receive after io.EOF returned a %s: %v", ty, err)
		}
		c.err[status.Code(err)]++
	}
}

func newTally(t *testing.T) *tally { return &tally{t: t, err: map[codes.Code]int{}} }

const nAgain = 1000

// TestServerRecvAfterEOF: once a server stream's RecvMsg returns io.EOF, no later one returns a message:
// in the handler, after the client cancels, and after the handler returned; for a method that is client
// streaming and one that is not (whose first RecvMsg itself reads to the end of the stream).
func TestServerRecvAfterEOF(t *testing.T) {
	for _, desc := range []grpc.StreamDesc{bidi, {ServerStreams: true}} {
		for _, cancelled := range []bool{false, true} {
			t.Run(fmt.Sprintf("clientStreams=%v,cancelled=%v", desc.ClientStreams, cancelled), func(t *testing.T) {
				in, end, after := newTally(t), newTally(t), newTally(t)
				for i := 0; i < 100; i++ {
					ctx, cancel := context.WithCancel(context.Background())
					atEOF, done := make(chan struct{}), make(chan grpc.ServerStream, 1)
					cs, _ := streamPair(t, ctx, desc, func(srv any, ss grpc.ServerStream) error {
						defer func() { done <- ss }()
						defer close(atEOF)
						if err := ss.RecvMsg(new(wrapperspb.StringValue)); err != nil {
							t.Errorf("first: %v", err)
						}
						if err := ss.RecvMsg(new(wrapperspb.StringValue)); err != io.EOF {
							t.Errorf("second: %v, want io.EOF", err)
							return nil
						}
						in.recv(ss.RecvMsg, nAgain)
						if cancelled {
							atEOF <- struct{}{}
							// across the cancellation, then after it
							for ss.Context().Err() == nil {
								end.recv(ss.RecvMsg, 1)
							}
							end.recv(ss.RecvMsg, nAgain)
						}
						return nil
					}, nil)
					if err := cs.SendMsg(wrapperspb.String(Msg)); err != nil {
						t.Fatal(err)
					}
					cs.CloseSend()
					if cancelled {
						<-atEOF
						cancel()
					}
					ss := <-done
					after.recv(ss.RecvMsg, nAgain) // the handler has returned
					time.Sleep(time.Millisecond)
					after.recv(ss.RecvMsg, nAgain)
					cancel()
				}
				fmt.Printf("%s: in the handler eof=%d err=%v; across a cancel eof=%d err=%v; after the handler eof=%d err=%v\n",
					t.Name(), in.eof, in.err, end.eof, end.err, after.eof, after.err)
			})
		}
	}
}

// TestServerNoRequest: a method that is not client streaming, called with no request: every RecvMsg is an
// error, none io.EOF (stream.go's cardinality check), so no receive follows an io.EOF there.
func TestServerNoRequest(t *testing.T) {
	c := newTally(t)
	done := make(chan struct{})
	cs, _ := streamPair(t, context.Background(), grpc.StreamDesc{ServerStreams: true}, func(srv any, ss grpc.ServerStream) error {
		defer close(done)
		c.recv(ss.RecvMsg, nAgain)
		return nil
	}, nil)
	cs.CloseSend()
	<-done
	if c.eof != 0 {
		t.Errorf("%d receives returned io.EOF", c.eof)
	}
	fmt.Printf("no request: eof=%d err=%v\n", c.eof, c.err)
}

// TestClientRecvAfterEOF: the client's side: once RecvMsg returns io.EOF no later one returns a message,
// also across the cancellation of the call's context and after the connection is closed.
func TestClientRecvAfterEOF(t *testing.T) {
	for _, desc := range []grpc.StreamDesc{bidi, {ServerStreams: true}} {
		t.Run(fmt.Sprintf("clientStreams=%v", desc.ClientStreams), func(t *testing.T) {
			open, cancelled, closed := newTally(t), newTally(t), newTally(t)
			for i := 0; i < 100; i++ {
				ctx, cancel := context.WithCancel(context.Background())
				cs, c := streamPair(t, ctx, desc, func(srv any, ss grpc.ServerStream) error {
					return ss.SendMsg(wrapperspb.String(Msg))
				}, nil)
				if !desc.ClientStreams {
					if err := cs.SendMsg(wrapperspb.String(Msg)); err != nil {
						t.Fatal(err)
					}
					cs.CloseSend()
				}
				if err := cs.RecvMsg(new(wrapperspb.StringValue)); err != nil {
					t.Fatal(err)
				}
				if err := cs.RecvMsg(new(wrapperspb.StringValue)); err != io.EOF {
					t.Fatalf("second: %v, want io.EOF", err)
				}
				open.recv(cs.RecvMsg, nAgain)
				go cancel()
				for ctx.Err() == nil {
					cancelled.recv(cs.RecvMsg, 1)
				}
				cancelled.recv(cs.RecvMsg, nAgain)
				c.Close()
				closed.recv(cs.RecvMsg, nAgain)
			}
			fmt.Printf("%s: eof=%d err=%v; across a cancel eof=%d err=%v; connection closed eof=%d err=%v\n",
				t.Name(), open.eof, open.err, cancelled.eof, cancelled.err, closed.eof, closed.err)
		})
	}
}

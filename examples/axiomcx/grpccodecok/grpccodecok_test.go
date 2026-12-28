// Package grpccodecok is the Go side of notes/axiom-review/grpc-codecok-switch.md (review of
// zp3-ax-reg/2026-12-28 @ d8b79778c95): real grpc-go and protobuf-go at etcd-grove's pins. Tests only,
// no Goose project.
package grpccodecok

import (
	"context"
	"io"
	"net"
	"os"
	"os/exec"
	"strings"
	"testing"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/types/known/wrapperspb"
)

// dial serves one unary method /S/M (reply made by h from a *StringValue request) and one bidi
// stream /S/B (run by sh), and returns a client connection.
func dial(t *testing.T, in func() any, h func(any) (any, error), sh func(grpc.ServerStream) error) *grpc.ClientConn {
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	s := grpc.NewServer()
	s.RegisterService(&grpc.ServiceDesc{ServiceName: "S", HandlerType: (*any)(nil),
		Methods: []grpc.MethodDesc{{MethodName: "M",
			Handler: func(_ any, _ context.Context, dec func(any) error, _ grpc.UnaryServerInterceptor) (any, error) {
				m := in()
				if err := dec(m); err != nil {
					return nil, err
				}
				return h(m)
			}}},
		Streams: []grpc.StreamDesc{{StreamName: "B", ServerStreams: true, ClientStreams: true,
			Handler: func(_ any, st grpc.ServerStream) error { return sh(st) }}},
	}, struct{}{})
	go s.Serve(lis)
	c, err := grpc.NewClient("passthrough:///"+lis.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { c.Close(); s.Stop() })
	return c
}

func newSV() any { return new(wrapperspb.StringValue) }

var sdesc = &grpc.StreamDesc{StreamName: "B", ServerStreams: true, ClientStreams: true}

// attack G: the program PutLinked.lean's invoke_put_never_nil says cannot panic.
func put(t *testing.T) {
	c := dial(t, func() any { return new(pb.PutRequest) },
		func(any) (any, error) { return &pb.PutResponse{Header: &pb.ResponseHeader{Revision: 2}}, nil }, nil)
	err := c.Invoke(context.Background(), "/S/M", &pb.PutRequest{Key: []byte("k")}, new(pb.PutResponse))
	if err == nil {
		panic("Put returned nil")
	}
}

func TestPutNeverNilPanics(t *testing.T) {
	if os.Getenv("GRPCCODECOK_CRASH") != "" {
		put(t)
		return
	}
	cmd := exec.Command(os.Args[0], "-test.run=^TestPutNeverNilPanics$")
	cmd.Env = append(os.Environ(), "GRPCCODECOK_CRASH=1")
	out, err := cmd.CombinedOutput()
	if err == nil || !strings.Contains(string(out), "panic: Put returned nil") {
		t.Fatalf("no panic: %v\n%s", err, out)
	}
}

// attack F: "secret" is an ordinary value: Marshal, a request, a reply and stream messages carry it.
func TestSecretMarshals(t *testing.T) {
	if _, err := proto.Marshal(wrapperspb.String("secret")); err != nil {
		t.Fatal(err)
	}
	c := dial(t, newSV, func(m any) (any, error) { return m, nil }, nil)
	out := new(wrapperspb.StringValue)
	if err := c.Invoke(context.Background(), "/S/M", wrapperspb.String("secret"), out); err != nil || out.Value != "secret" {
		t.Fatal(err, out)
	}
}

const bad = "\xff"

// Messages that do not marshal: each send returns an error, nothing is delivered.
func TestInvalidUTF8(t *testing.T) {
	calls := 0
	c := dial(t, newSV, func(any) (any, error) { calls++; return wrapperspb.String(bad), nil },
		func(st grpc.ServerStream) error {
			if err := st.RecvMsg(newSV()); err != nil {
				return err
			}
			e1 := st.SendMsg(wrapperspb.String(bad))
			e2 := st.SendMsg(wrapperspb.String("after"))
			t.Logf("server stream: SendMsg(bad)=%v, then SendMsg(ok)=%v", e1, e2)
			if e1 == nil {
				t.Error("server SendMsg(bad) returned nil")
			}
			return nil
		})
	err := c.Invoke(context.Background(), "/S/M", wrapperspb.String(bad), newSV())
	t.Logf("request: %v", err)
	if err == nil || calls != 0 {
		t.Fatal("bad request went out")
	}
	err = c.Invoke(context.Background(), "/S/M", wrapperspb.String("x"), newSV())
	t.Logf("reply: %v (handler ran %d times)", err, calls)
	if err == nil {
		t.Fatal("bad reply returned nil")
	}
	st, err := c.NewStream(context.Background(), sdesc, "/S/B")
	if err != nil {
		t.Fatal(err)
	}
	if err := st.SendMsg(wrapperspb.String("x")); err != nil {
		t.Fatal(err)
	}
	for {
		m := new(wrapperspb.StringValue)
		err := st.RecvMsg(m)
		t.Logf("client stream: RecvMsg = %q, %v", m.Value, err)
		if err == nil && m.Value != "after" {
			t.Fatal("a bad message was delivered")
		}
		if err != nil {
			break
		}
	}
	st, err = c.NewStream(context.Background(), sdesc, "/S/B")
	if err != nil {
		t.Fatal(err)
	}
	err = st.SendMsg(wrapperspb.String(bad))
	t.Logf("client stream: SendMsg(bad)=%v", err)
	if err == nil {
		t.Fatal("client SendMsg(bad) returned nil")
	}
}

// Evil is a hand-written message type: the PbModel* methods a proof would be about could be
// StringValue's on Mine, while real protobuf goes through ProtoReflect, which is Other's.
type Evil struct {
	Mine, Other *wrapperspb.StringValue
}

func (e *Evil) ProtoReflect() protoreflect.Message { return e.Other.ProtoReflect() }

func TestHandWrittenType(t *testing.T) {
	c := dial(t, newSV, func(m any) (any, error) { return m, nil }, nil)
	out := new(wrapperspb.StringValue)
	err := c.Invoke(context.Background(), "/S/M", &Evil{wrapperspb.String("mine"), wrapperspb.String("other")}, out)
	t.Logf("sent Evil{Mine: mine, Other: other}: got %q, %v", out.Value, err)
	if err != nil || out.Value != "other" {
		t.Fatal("unexpected")
	}
}

// nil messages: an untyped nil reply, a typed nil reply and a typed nil request.
func TestNil(t *testing.T) {
	var r any
	c := dial(t, newSV, func(any) (any, error) { return r, nil }, nil)
	err := c.Invoke(context.Background(), "/S/M", wrapperspb.String("x"), newSV())
	t.Logf("untyped nil reply: %v", err)
	if err != nil { // rpc_util.go's encode: "NOTE: typed nils will not be caught by this check", nil encodes to nothing
		t.Fatal(err)
	}
	r = (*wrapperspb.StringValue)(nil)
	out := wrapperspb.String("old")
	err = c.Invoke(context.Background(), "/S/M", (*wrapperspb.StringValue)(nil), out)
	t.Logf("typed nil request and reply into a non-blank message: %q, %v", out.Value, err)
	if err != nil || out.Value != "" {
		t.Fatal("unexpected")
	}
}

// A message sent on a stream may be changed as soon as SendMsg returns, both ways, and a receive
// into a non-blank message resets it.
func TestReuse(t *testing.T) {
	const n = 2000
	c := dial(t, newSV, nil, func(st grpc.ServerStream) error {
		in, out := new(wrapperspb.StringValue), new(wrapperspb.StringValue)
		for {
			if err := st.RecvMsg(in); err == io.EOF {
				return nil
			} else if err != nil {
				return err
			}
			out.Value = in.Value
			if err := st.SendMsg(out); err != nil {
				return err
			}
			out.Value = "clobbered"
		}
	})
	st, err := c.NewStream(context.Background(), sdesc, "/S/B")
	if err != nil {
		t.Fatal(err)
	}
	go func() {
		m := new(wrapperspb.StringValue)
		for i := 0; i < n; i++ {
			m.Value = strings.Repeat("a", i%5) // "" included: the receiver must reset
			if err := st.SendMsg(m); err != nil {
				t.Error(err)
			}
			m.Value = "clobbered"
		}
		st.CloseSend()
	}()
	m := wrapperspb.String("junk")
	for i := 0; i < n; i++ {
		if err := st.RecvMsg(m); err != nil {
			t.Fatal(err)
		}
		if m.Value != strings.Repeat("a", i%5) {
			t.Fatalf("message %d: %q", i, m.Value)
		}
	}
}

func deepReq(ops int) *pb.TxnRequest {
	r := &pb.TxnRequest{}
	for i := 0; i < ops; i++ {
		r = &pb.TxnRequest{Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestTxn{RequestTxn: r}}}}
	}
	return r
}

func deepRep(ops int) *pb.TxnResponse {
	r := &pb.TxnResponse{}
	for i := 0; i < ops; i++ {
		r = &pb.TxnResponse{Responses: []*pb.ResponseOp{{Response: &pb.ResponseOp_ResponseTxn{ResponseTxn: r}}}}
	}
	return r
}

// The recursion limit counts messages: k nested operations are 2k+1 levels. Marshal never checks it;
// Unmarshal accepts 10000 levels (9999 here, the count being odd) and refuses 10001.
func TestTxnDepth(t *testing.T) {
	for _, k := range []int{4999, 5000} {
		for _, m := range []proto.Message{deepReq(k), deepRep(k)} {
			b, err := proto.Marshal(m)
			if err != nil {
				t.Fatal(err)
			}
			uerr := proto.Unmarshal(b, m.ProtoReflect().New().Interface())
			t.Logf("%T: %d levels: Marshal nil, Unmarshal %v", m, 2*k+1, uerr)
			if (uerr == nil) != (2*k+1 <= 10000) {
				t.Fatal("not the model's boundary")
			}
		}
	}
	// 4999 txns, the innermost with a Range (2 levels: 9999), and one RequestOp around it: 10000.
	leaf := &pb.TxnRequest{Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestRange{RequestRange: &pb.RangeRequest{Key: []byte("k")}}}}}
	for i := 0; i < 4998; i++ {
		leaf = &pb.TxnRequest{Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestTxn{RequestTxn: leaf}}}}
	}
	b, _ := proto.Marshal(leaf)
	t.Logf("9999 levels ending in a Range: %v", proto.Unmarshal(b, new(pb.TxnRequest)))
	b, _ = proto.Marshal(&pb.RequestOp{Request: &pb.RequestOp_RequestTxn{RequestTxn: leaf}})
	if err := proto.Unmarshal(b, new(pb.RequestOp)); err != nil {
		t.Fatalf("10000 levels: %v", err)
	}
	// over grpc: the client's send succeeds, the server's decode refuses.
	ran := false
	c := dial(t, func() any { return new(pb.TxnRequest) }, func(any) (any, error) { ran = true; return deepRep(5000), nil }, nil)
	err := c.Invoke(context.Background(), "/S/M", deepReq(5000), new(pb.TxnResponse))
	t.Logf("10001-level request: %v", status.Convert(err))
	if err == nil || ran {
		t.Fatal("unexpected")
	}
	err = c.Invoke(context.Background(), "/S/M", deepReq(1), new(pb.TxnResponse))
	t.Logf("10001-level reply: %v", status.Convert(err))
	if err == nil || !ran {
		t.Fatal("unexpected")
	}
}

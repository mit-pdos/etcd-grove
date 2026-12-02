// Package grpcwild is the evidence for the wildcard form of the trust-boundary axiom
// grpc.Server.Serve.wp_proof (Proof/google_golang_org/grpc/Server__Serve.lean; grpcServeTokOn,
// Proof/google_golang_org/grpc/InvGrpcRun.lean; quepaxa-plain plan §9 axiom 10, 2026-12-01).
//
// The claim: a grpc server served on a listener at a wildcard "0.0.0.0:p" serves, as its table
// says, every connection the listener accepts, whatever valid address with port p it was dialed to;
// grpc dispatches no call on the local address (it records it only in the handler's peer).
//
// Run against grpc-go v1.84.0 (examples/go.mod):
//
//	GOTOOLCHAIN=go1.27.3 go test ./stdlib/grpcwild/
//
// and against the trusted model (models/grpc, whose Serve the axiom's docstring follows):
//
//	GOTOOLCHAIN=go1.27.3 models/grpc/gomodel.py examples test ./stdlib/grpcwild/
package grpcwild

import (
	"context"
	"net"
	"strconv"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/peer"
	"google.golang.org/protobuf/types/known/wrapperspb"
)

type echoServer interface {
	Echo(context.Context, *wrapperspb.StringValue) (*wrapperspb.StringValue, error)
}

type echo struct{}

// Echo answers the request's value, prefixed with the local address the call's connection was
// dialed to.
func (echo) Echo(ctx context.Context, in *wrapperspb.StringValue) (*wrapperspb.StringValue, error) {
	p, _ := peer.FromContext(ctx)
	la := "?"
	if p != nil && p.LocalAddr != nil {
		la = p.LocalAddr.String()
	}
	return wrapperspb.String(la + "|" + in.GetValue()), nil
}

func echoHandler(srv any, ctx context.Context, dec func(any) error, _ grpc.UnaryServerInterceptor) (any, error) {
	in := new(wrapperspb.StringValue)
	if err := dec(in); err != nil {
		return nil, err
	}
	return srv.(echoServer).Echo(ctx, in)
}

var desc = grpc.ServiceDesc{
	ServiceName: "grpcwild.Echo",
	HandlerType: (*echoServer)(nil),
	Methods:     []grpc.MethodDesc{{MethodName: "Echo", Handler: echoHandler}},
}

// TestServeWildcard: Serve on "0.0.0.0:p"; calls dialed to 127.0.0.1:p, 127.0.0.2:p and 127.1.2.3:p
// (all on Linux's loopback) are each served by the table's handler, on a connection to the address
// dialed.
func TestServeWildcard(t *testing.T) {
	lis, err := net.Listen("tcp", "0.0.0.0:0")
	if err != nil {
		t.Fatal(err)
	}
	port := strconv.Itoa(lis.Addr().(*net.TCPAddr).Port)
	s := grpc.NewServer()
	s.RegisterService(&desc, echo{})
	done := make(chan error, 1)
	go func() { done <- s.Serve(lis) }()
	defer func() {
		s.Stop()
		<-done
	}()
	for _, host := range []string{"127.0.0.1", "127.0.0.2", "127.1.2.3"} {
		addr := host + ":" + port
		cc, err := grpc.NewClient("passthrough:///"+addr, grpc.WithTransportCredentials(insecure.NewCredentials()))
		if err != nil {
			t.Fatalf("%s: NewClient: %v", addr, err)
		}
		for i := 0; i < 3; i++ {
			ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
			out := new(wrapperspb.StringValue)
			err := cc.Invoke(ctx, "/grpcwild.Echo/Echo", wrapperspb.String("x"+strconv.Itoa(i)), out)
			cancel()
			if err != nil {
				t.Fatalf("%s: Invoke: %v", addr, err)
			}
			if want := addr + "|x" + strconv.Itoa(i); out.GetValue() != want {
				t.Fatalf("%s: got %q, want %q", addr, out.GetValue(), want)
			}
		}
		cc.Close()
	}
}

// TestServeWildcardUnimplemented: a method with no entry gets Unimplemented, at any address the
// wildcard takes, as at a specific address.
func TestServeWildcardUnimplemented(t *testing.T) {
	lis, err := net.Listen("tcp", "0.0.0.0:0")
	if err != nil {
		t.Fatal(err)
	}
	port := strconv.Itoa(lis.Addr().(*net.TCPAddr).Port)
	s := grpc.NewServer()
	s.RegisterService(&desc, echo{})
	done := make(chan error, 1)
	go func() { done <- s.Serve(lis) }()
	defer func() {
		s.Stop()
		<-done
	}()
	cc, err := grpc.NewClient("passthrough:///127.0.0.2:"+port, grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	defer cc.Close()
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	err = cc.Invoke(ctx, "/grpcwild.Echo/Nope", wrapperspb.String("x"), new(wrapperspb.StringValue))
	if err == nil {
		t.Fatal("an unregistered method answered")
	}
	t.Logf("unregistered method: %v", err)
}

// Package detailsbin measures a way for a grpc handler to choose the client's error description that
// is not the handler's returned error: a grpc-status-details-bin trailer (a known gap,
// notes/axiom-review/grpc-details-bin-trailer.md).
package detailsbin

import (
	"context"
	"net"
	"testing"

	spb "google.golang.org/genproto/googleapis/rpc/status"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/metadata"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/known/wrapperspb"
)

const (
	desc     = "etcdserver: permission denied" // the trailer's
	returned = "something else"                // the handler's error's
)

// callWith calls a method whose handler runs set and fails with returned.
func callWith(t *testing.T, set func(ctx context.Context) error) string {
	t.Helper()
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	gs := grpc.NewServer()
	gs.RegisterService(&grpc.ServiceDesc{ServiceName: "s.S", HandlerType: (*any)(nil),
		Methods: []grpc.MethodDesc{{MethodName: "M",
			Handler: func(_ any, ctx context.Context, _ func(any) error, _ grpc.UnaryServerInterceptor) (any, error) {
				if err := set(ctx); err != nil {
					return nil, err
				}
				return nil, status.Error(codes.PermissionDenied, returned)
			}}}}, struct{}{})
	go gs.Serve(lis)
	defer gs.Stop()
	cc, err := grpc.NewClient("passthrough:///"+lis.Addr().String(),
		grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	defer cc.Close()
	err = cc.Invoke(context.Background(), "/s.S/M", wrapperspb.String("x"), new(wrapperspb.StringValue))
	return status.Convert(err).Message()
}

// TestDetailsBin: the client sees the trailer's description for SetTrailer of grpc-status-details-bin
// (with the returned status's code), and the returned one for SetHeader and for a grpc-message trailer.
func TestDetailsBin(t *testing.T) {
	bin, err := proto.Marshal(&spb.Status{Code: int32(codes.PermissionDenied), Message: desc})
	if err != nil {
		t.Fatal(err)
	}
	details := metadata.Pairs("grpc-status-details-bin", string(bin))
	for _, c := range []struct {
		name string
		set  func(context.Context) error
		want string
	}{
		{"SetTrailer details-bin", func(ctx context.Context) error { return grpc.SetTrailer(ctx, details) }, desc},
		{"SetHeader details-bin", func(ctx context.Context) error { return grpc.SetHeader(ctx, details) }, returned},
		{"SetTrailer grpc-message", func(ctx context.Context) error {
			return grpc.SetTrailer(ctx, metadata.Pairs("grpc-message", desc))
		}, returned},
	} {
		if got := callWith(t, c.set); got != c.want {
			t.Errorf("%s: description %q, want %q", c.name, got, c.want)
		}
	}
}

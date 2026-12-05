// Package authnounimpl holds the Go check of the narrow re-review of #84 part 2 AO3's interim (b)
// (b19ef05b23; notes/axiom-review/p2-AO3.md, "Re-review of (b)"). Tests only, no Goose project.
//
// Under (b), etcdSvcOn routes Auth/Authenticate at an auth-on view to etcdSvcRest, which has no law. So a
// program proving grpcServes for its own server must leave Authenticate unregistered: the only way to serve
// a lawless entry. The fake server below serves other auth-on names (KV.Range answering ErrAuthNotEnabled,
// Auth.UserAdd) but not Authenticate. clientv3.New with a user name issues exactly one RPC, getToken's
// Authenticate (client/v3/client.go:297 at the pin), which gets Unimplemented. clientv3 neither maps
// Unimplemented to ErrAuthNotEnabled nor retries it, so New fails, and New_user_dist's error arm holds. This
// test passes as a positive check of (b): it fails if New ever succeeds against such a server.
// (examples/axiomcx/authnotenabled is the refuted df11a127bb form's counterexample.)
package authnounimpl

import (
	"context"
	"net"
	"testing"
	"time"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	clientv3 "go.etcd.io/etcd/client/v3"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
)

type kv struct{ pb.UnimplementedKVServer }

func (kv) Range(context.Context, *pb.RangeRequest) (*pb.RangeResponse, error) {
	return nil, rpctypes.ErrGRPCAuthNotEnabled
}

func userAddH(srv any, ctx context.Context, dec func(any) error, _ grpc.UnaryServerInterceptor) (any, error) {
	in := new(pb.AuthUserAddRequest)
	if err := dec(in); err != nil {
		return nil, err
	}
	return nil, rpctypes.ErrGRPCAuthNotEnabled
}

var authNoAuthn = grpc.ServiceDesc{
	ServiceName: "etcdserverpb.Auth",
	HandlerType: (*any)(nil),
	Methods:     []grpc.MethodDesc{{MethodName: "UserAdd", Handler: userAddH}},
	Metadata:    "rpc.proto",
}

func TestNewFailsWithoutAuthenticate(t *testing.T) {
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	s := grpc.NewServer()
	pb.RegisterKVServer(s, kv{})
	s.RegisterService(&authNoAuthn, struct{}{})
	go s.Serve(lis)
	defer s.Stop()
	cl, err := clientv3.New(clientv3.Config{Endpoints: []string{lis.Addr().String()},
		Username: "alice", Password: "pw", DialTimeout: 5 * time.Second})
	if err == nil {
		cl.Close()
		t.Fatal("New succeeded without Authenticate")
	}
	st, _ := status.FromError(err)
	t.Logf("New failed: %v (code %v)", err, st.Code())
	if st.Code() != codes.Unimplemented {
		t.Fatalf("unexpected code %v", st.Code())
	}
}

// Package pbtrees: what grpc really delivers for the messages whose wire trees leave fields out
// (etc/pbtree-known.txt, #102): the evidence of the trace, not a counterexample.
package pbtrees

import (
	"context"
	"io"
	"net"
	"testing"

	"go.etcd.io/etcd/api/v3/authpb"
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
)

type authSrv struct {
	pb.UnimplementedAuthServer
	add chan *pb.AuthUserAddRequest
}

var hdr = &pb.ResponseHeader{ClusterId: 1, MemberId: 2, Revision: 3, RaftTerm: 4}

func (s *authSrv) AuthEnable(context.Context, *pb.AuthEnableRequest) (*pb.AuthEnableResponse, error) {
	return &pb.AuthEnableResponse{Header: hdr}, nil
}
func (s *authSrv) UserAdd(_ context.Context, r *pb.AuthUserAddRequest) (*pb.AuthUserAddResponse, error) {
	s.add <- r
	return &pb.AuthUserAddResponse{Header: hdr}, nil
}
func (s *authSrv) UserGrantRole(context.Context, *pb.AuthUserGrantRoleRequest) (*pb.AuthUserGrantRoleResponse, error) {
	return &pb.AuthUserGrantRoleResponse{Header: hdr}, nil
}
func (s *authSrv) RoleAdd(context.Context, *pb.AuthRoleAddRequest) (*pb.AuthRoleAddResponse, error) {
	return &pb.AuthRoleAddResponse{Header: hdr}, nil
}
func (s *authSrv) RoleGrantPermission(context.Context, *pb.AuthRoleGrantPermissionRequest) (*pb.AuthRoleGrantPermissionResponse, error) {
	return &pb.AuthRoleGrantPermissionResponse{Header: hdr}, nil
}
func (s *authSrv) Authenticate(context.Context, *pb.AuthenticateRequest) (*pb.AuthenticateResponse, error) {
	return &pb.AuthenticateResponse{Header: hdr, Token: "tok"}, nil
}

type watchSrv struct {
	pb.UnimplementedWatchServer
	got chan *pb.WatchRequest
}

func (s *watchSrv) Watch(st pb.Watch_WatchServer) error {
	for {
		r, err := st.Recv()
		if err == io.EOF {
			return nil
		}
		if err != nil {
			return err
		}
		s.got <- r
	}
}

func dial(t *testing.T) (*grpc.ClientConn, *authSrv, *watchSrv) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	a, w := &authSrv{add: make(chan *pb.AuthUserAddRequest, 1)}, &watchSrv{got: make(chan *pb.WatchRequest, 1)}
	g := grpc.NewServer()
	pb.RegisterAuthServer(g, a)
	pb.RegisterWatchServer(g, w)
	go g.Serve(l)
	t.Cleanup(g.Stop)
	c, err := grpc.NewClient(l.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { c.Close() })
	return c, a, w
}

// The decoded replies have the Header the server set; their trees store Header nil.
func TestReplyHeaders(t *testing.T) {
	c, a, _ := dial(t)
	ctx, k := context.Background(), pb.NewAuthClient(c)
	must := func(name string, h *pb.ResponseHeader, err error) {
		if err != nil {
			t.Fatal(name, err)
		}
		t.Logf("%s: Header nil: %v (%v)", name, h == nil, h)
		if h == nil {
			t.Errorf("%s: Header nil", name)
		}
	}
	r1, err := k.AuthEnable(ctx, &pb.AuthEnableRequest{})
	must("AuthEnable", r1.GetHeader(), err)
	r2, err := k.UserAdd(ctx, &pb.AuthUserAddRequest{Name: "u"})
	must("UserAdd", r2.GetHeader(), err)
	<-a.add
	r3, err := k.UserGrantRole(ctx, &pb.AuthUserGrantRoleRequest{})
	must("UserGrantRole", r3.GetHeader(), err)
	r4, err := k.RoleAdd(ctx, &pb.AuthRoleAddRequest{})
	must("RoleAdd", r4.GetHeader(), err)
	r5, err := k.RoleGrantPermission(ctx, &pb.AuthRoleGrantPermissionRequest{})
	must("RoleGrantPermission", r5.GetHeader(), err)
	r6, err := k.Authenticate(ctx, &pb.AuthenticateRequest{})
	must("Authenticate", r6.GetHeader(), err)
	if r6.Token != "tok" {
		t.Errorf("Token %q", r6.Token)
	}
}

// A program that believes the tree panics.
func TestBelievesTree(t *testing.T) {
	c, _, _ := dial(t)
	defer func() { t.Logf("recovered: %v", recover()) }()
	r, err := pb.NewAuthClient(c).AuthEnable(context.Background(), &pb.AuthEnableRequest{})
	if err != nil {
		t.Fatal(err)
	}
	if r.Header != nil {
		panic("Header is not nil")
	}
	t.Error("no panic")
}

func TestUserAdd(t *testing.T) {
	c, a, _ := dial(t)
	k := pb.NewAuthClient(c)
	for _, x := range []*pb.AuthUserAddRequest{
		{Name: "u", Password: "p"},
		{Name: "u", Password: "p", Options: &authpb.UserAddOptions{}},
		{Name: "u", Options: &authpb.UserAddOptions{NoPassword: true}},
		{Name: "u", HashedPassword: "h"},
	} {
		if _, err := k.UserAdd(context.Background(), x); err != nil {
			t.Fatal(err)
		}
		r := <-a.add
		t.Logf("sent Options nil=%v NoPassword=%v Hashed=%q; got Options nil=%v NoPassword=%v Hashed=%q",
			x.Options == nil, x.Options.GetNoPassword(), x.HashedPassword, r.Options == nil, r.Options.GetNoPassword(), r.HashedPassword)
		if (x.Options == nil) != (r.Options == nil) || x.Options.GetNoPassword() != r.Options.GetNoPassword() || x.HashedPassword != r.HashedPassword {
			t.Error("changed on the wire")
		}
	}
}

func TestWatchOther(t *testing.T) {
	c, _, w := dial(t)
	st, err := pb.NewWatchClient(c).Watch(context.Background())
	if err != nil {
		t.Fatal(err)
	}
	for n, x := range map[string]*pb.WatchRequest{
		"no union":           {},
		"wrapper, nil inner": {RequestUnion: &pb.WatchRequest_CreateRequest{}},
		"create":             {RequestUnion: &pb.WatchRequest_CreateRequest{CreateRequest: &pb.WatchCreateRequest{Key: []byte("k")}}},
	} {
		if err := st.Send(x); err != nil {
			t.Fatal(err)
		}
		r := <-w.got
		t.Logf("%s: got RequestUnion %T, create nil: %v", n, r.RequestUnion, r.GetCreateRequest() == nil)
		if n == "no union" && r.RequestUnion != nil {
			t.Error("union set")
		}
	}
	st.CloseSend()
}

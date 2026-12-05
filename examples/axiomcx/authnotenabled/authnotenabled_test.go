// Package authnotenabled holds the Go check of the axiom review of #84 part 2 AO3
// (notes/axiom-review/p2-AO3.md): the refutation of df11a127bb, where etcdSvc's auth-on arm
// (etcdSvcOn, S2Interim.lean) defined Auth/Authenticate as `etcdAuthenticateSpecV Γ` (success:
// `tokLogD Γ.kv.rlog t user`; every error allowed, with no content). Tests only, no Goose project.
//
// New_user_dist's success post names a member `mid` and gives `passwordChecked (.on (Γ.au mid)) user
// rev nil ∨ enabledVerdict (.on (Γ.au mid)) false`, both of which need a recorded state of the
// authority `Γ.au mid`. clientv3's getToken (client/v3/client.go:297-301 at the pin) turns
// ErrAuthNotEnabled into a successful New. A program that picks an auth-on view with an empty auth
// history of its own, sets the address fact and serves only Authenticate, answering
// rpctypes.ErrGRPCAuthNotEnabled, meets that entry (an error needs only `□ ∀ d, Ψe d`); New then
// succeeds, and the post's lookup in the empty history is False, so the panic below was "proved"
// unreachable. This test passes as a negative: it checks that New does succeed against such a fake
// server, which is what made the df11a127bb form unsound. The fix gives the entry's success the
// member's passwordChecked at Γ.au mid and the ErrAuthNotEnabled error enabledVerdict at Γ.au mid
// (names a fake cannot choose; notes/axiom-review/p2-AO3.md, "The fix").
//
// The form applied since (interim (b), notes/axiom-review/p2-AO3.md §3.1) is not refutable by this test:
// etcdSvcOn routes Auth/Authenticate to etcdSvcRest, which has no law, so New's ErrAuthNotEnabled path is
// again over a lawless entry. A program cannot prove grpcServes for a server registering Authenticate under
// it, so it cannot set the address fact this fake server needs; New_user_dist is again an axiom over an
// undefined entry.
package authnotenabled

import (
	"context"
	"net"
	"testing"
	"time"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	clientv3 "go.etcd.io/etcd/client/v3"
	"google.golang.org/grpc"
)

// A gRPC server that is not an etcd member: Authenticate always answers ErrAuthNotEnabled.
type fakeAuth struct{ pb.UnimplementedAuthServer }

func (fakeAuth) Authenticate(context.Context, *pb.AuthenticateRequest) (*pb.AuthenticateResponse, error) {
	return nil, rpctypes.ErrGRPCAuthNotEnabled
}

// New with a user name succeeds against the fake server (the refuted form's counterexample: under
// df11a127bb a proof derives that this success is impossible, `if err == nil { panic(...) }`).
func TestNewSucceedsOnFakeAuthNotEnabled(t *testing.T) {
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	s := grpc.NewServer()
	pb.RegisterAuthServer(s, fakeAuth{})
	go s.Serve(lis)
	defer s.Stop()

	cl, err := clientv3.New(clientv3.Config{
		Endpoints:   []string{lis.Addr().String()},
		Username:    "alice",
		Password:    "pw",
		DialTimeout: 5 * time.Second,
	})
	if err != nil {
		t.Fatalf("New failed against the fake ErrAuthNotEnabled server: %v (the counterexample no longer reproduces)", err)
	}
	cl.Close()
	t.Log("New succeeded against a fake server answering ErrAuthNotEnabled: the df11a127bb entry is refuted")
}

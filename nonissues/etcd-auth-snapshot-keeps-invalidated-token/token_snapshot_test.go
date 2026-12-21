package auth_test

import (
	"context"
	"testing"

	"go.uber.org/zap"
	"golang.org/x/crypto/bcrypt"
	"google.golang.org/grpc/metadata"

	"go.etcd.io/etcd/api/v3/authpb"
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/server/v3/auth"
	betesting "go.etcd.io/etcd/server/v3/storage/backend/testing"
	"go.etcd.io/etcd/server/v3/storage/schema"
)

func appliedIndex(uint64) <-chan struct{} { c := make(chan struct{}); close(c); return c }

// member is a member's auth store (the simple token provider), auth on, with root and user w
// (password "old") whose role rw has READWRITE on key k, and w's token from Authenticate.
func member(t *testing.T) (auth.AuthStore, auth.AuthBackend, string) {
	lg := zap.NewNop()
	be, _ := betesting.NewDefaultTmpBackend(t)
	t.Cleanup(func() { betesting.Close(t, be) })
	abe := schema.NewAuthBackend(lg, be)
	tp, err := auth.NewTokenProvider(lg, "simple", appliedIndex, 300e9)
	if err != nil {
		t.Fatal(err)
	}
	as := auth.NewAuthStore(lg, abe, tp, bcrypt.MinCost)
	must := func(_ any, err error) {
		if err != nil {
			t.Fatal(err)
		}
	}
	must(as.UserAdd(&pb.AuthUserAddRequest{Name: "root", Password: "r", Options: &authpb.UserAddOptions{}}))
	must(as.UserGrantRole(&pb.AuthUserGrantRoleRequest{User: "root", Role: "root"}))
	must(as.RoleAdd(&pb.AuthRoleAddRequest{Name: "rw"}))
	must(as.RoleGrantPermission(&pb.AuthRoleGrantPermissionRequest{Name: "rw",
		Perm: &authpb.Permission{PermType: authpb.READWRITE, Key: []byte("k")}}))
	must(as.UserAdd(&pb.AuthUserAddRequest{Name: "w", Password: "old", Options: &authpb.UserAddOptions{}}))
	must(as.UserGrantRole(&pb.AuthUserGrantRoleRequest{User: "w", Role: "rw"}))
	if err := as.AuthEnable(); err != nil {
		t.Fatal(err)
	}
	ctx := context.WithValue(context.WithValue(context.Background(), auth.AuthenticateParamIndex{}, uint64(7)),
		auth.AuthenticateParamSimpleTokenPrefix{}, "pfx")
	resp, err := as.Authenticate(ctx, "w", "old")
	if err != nil {
		t.Fatal(err)
	}
	return as, abe, resp.Token
}

func tokenCtx(tok string) context.Context {
	return metadata.NewIncomingContext(context.Background(), metadata.Pairs("token", tok))
}

// TestPasswordChangeBySnapshotKeepsToken: a member that applies w's password change invalidates w's
// token (store.go's UserChangePassword calls invalidateUser); a member that learns of the change by
// installing a snapshot (EtcdServer.applySnapshot calls authStore.Recover with the snapshot's
// backend) keeps it, and a Put with it is permitted.
func TestPasswordChangeBySnapshotKeepsToken(t *testing.T) {
	applied, _, tok := member(t)
	if _, err := applied.UserChangePassword(&pb.AuthUserChangePasswordRequest{Name: "w", Password: "new"}); err != nil {
		t.Fatal(err)
	}
	if _, err := applied.AuthInfoFromCtx(tokenCtx(tok)); err == nil {
		t.Fatal("control: the token is valid after the change was applied")
	}

	lagging, _, tok := member(t)
	leader, leaderBe, _ := member(t)
	if _, err := leader.UserChangePassword(&pb.AuthUserChangePasswordRequest{Name: "w", Password: "new"}); err != nil {
		t.Fatal(err)
	}
	lagging.Recover(leaderBe)
	ai, err := lagging.AuthInfoFromCtx(tokenCtx(tok))
	if err != nil {
		return
	}
	if err := lagging.IsPutPermitted(ai, []byte("k")); err == nil {
		t.Fatalf("after the password change was installed by a snapshot, the token from before it is still valid (user %q, auth revision %d, the store's %d) and its Put is permitted",
			ai.Username, ai.Revision, lagging.Revision())
	}
}

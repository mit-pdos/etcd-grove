package client

import (
	"context"
	"fmt"
	"math/rand/v2"
	"os"
	"strings"
	"testing"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/walarea"
)

// TestAuthAdminThreeMembers: the authAdmin workload against three in-process members with the token
// provider (etcdstart.StartMembersAuth, as authN's): it is checked, with every permitted request
// returning (no fault here, so each refusal follows a grant that was in effect); and its check is not
// vacuous: aaRevoked panics on a principal that is still permitted (root, afterwards), and passes on
// one that is refused (a client with no credentials).
func TestAuthAdminThreeMembers(t *testing.T) {
	pfx := fmt.Sprintf("authadmin%d", os.Getpid()%100000)
	base := uint64(24000 + 10*rand.IntN(1000))
	ms := etcdstart.Members(pfx, 3, base, base+3)
	walarea.ResetMembers(t, ms)
	// removed when the test ends (after the deferred Stops): each member's WAL preallocates 64 MB
	t.Cleanup(func() {
		for _, m := range ms {
			os.RemoveAll(walarea.Area(m.Name))
			os.RemoveAll(walarea.DataDir(m.Name))
		}
	})
	srvs, err := etcdstart.StartMembersAuth(ms, pfx, etcdstart.NoSnapCount, etcdstart.NoSnapCatchUp, zap.NewNop())
	if err != nil {
		t.Fatal(err)
	}
	var eps []string
	for i, m := range ms {
		defer srvs[i].Stop()
		if err := etcdstart.Serve(srvs[i], m.Client); err != nil {
			t.Fatal(err)
		}
		eps = append(eps, m.Client)
	}
	if !AwaitCluster(eps) {
		t.Fatal("the cluster never served a read")
	}
	r := RunAuthAdmin(eps, func() {})
	t.Logf("authAdmin: %v", r)
	if !r.Checked || r.Note != "permitted requests returned: 12 of 12" {
		t.Fatalf("not checked, or a permitted request failed: %v", r)
	}
	root, err := newUserClient(eps[1], "root", rootPw)
	if err != nil {
		t.Fatal(err)
	}
	defer root.Close()
	if !panics(func() { aaRevoked(root, "root", "nothing", "root/x") }) {
		t.Fatal("aaRevoked did not panic on a permitted principal")
	}
	// aaPwRefused is live: it panics on a password that is still valid, and passes on a wrong one
	if !panics(func() { aaPwRefused(eps[1], "root", rootPw, "nothing") }) {
		t.Fatal("aaPwRefused did not panic on a valid password")
	}
	if panics(func() { aaPwRefused(eps[1], "root", rootPw+"x", "nothing") }) {
		t.Fatal("aaPwRefused panicked on a wrong password")
	}
	// aaUse does not panic on a permitted principal, and both its requests return
	if n := aaUse(root, "root", false, "root/g"); n != 2 {
		t.Fatalf("root's permitted requests: %d of 2 returned", n)
	}
	// aaAnswers and aaNotAdmin are live on the state the workload leaves (users {root}, role rw with its
	// permission, auth on): the right answers pass, and each wrong one is the panic of its request
	right := aaState{role: true, perm: true, on: true}
	fires := func(what string, req string, c *clientv3.Client, s aaState) {
		t.Helper()
		var got any
		func() {
			defer func() { got = recover() }()
			aaAnswers(c, "nothing", s)
		}()
		if req == "" && got != nil || req != "" && (got == nil || !strings.HasPrefix(got.(string), "dist authAdmin: "+req+" ")) {
			t.Fatalf("aaAnswers, %s: want a panic of %q, got %v", what, req, got)
		}
		t.Logf("aaAnswers, %s: %v", what, got)
	}
	fires("right", "", root, right)
	fires("a user missing", "UserList", root, aaState{user: true, role: true, perm: true, on: true})
	fires("a role too many", "RoleList", root, aaState{on: true})
	fires("a permission too many", "RoleGet", root, aaState{role: true, on: true})
	fires("auth on", "AuthStatus", root, aaState{role: true, perm: true})
	if !panics(func() { aaNotAdmin(root, "root") }) {
		t.Fatal("aaNotAdmin did not panic on root")
	}
	// aaRevoked's check, live on a refused principal: a client with no credentials while auth is on
	// (step 7's) is refused, so aaRevoked does not panic
	anon, err := newClient([]string{eps[2]})
	if err != nil {
		t.Fatal(err)
	}
	defer anon.Close()
	if panics(func() { aaRevoked(anon, "anon", "nothing (auth on)", "anon/x") }) {
		t.Fatal("aaRevoked panicked on a client with no credentials while auth is on")
	}
	// aaUse's check is live, for a client with no credentials (ErrUserEmpty) ...
	if !panics(func() { aaUse(anon, "anon", true, "anon/y") }) {
		t.Fatal("aaUse did not panic on a refused client with no credentials")
	}
	// ... and for a user (ErrPermissionDenied): w, made again, before and after its role loses the range
	if !aaGrant(root, false) ||
		!aaReq(func(ctx context.Context) error { _, err := root.Auth.UserAdd(ctx, aaUser, aaPw1); return err }) ||
		!aaGrantUser(root) {
		t.Fatal("w's grants failed")
	}
	w, err := newUserClient(eps[1], aaUser, aaPw1)
	if err != nil {
		t.Fatal(err)
	}
	defer w.Close()
	if n := aaUse(w, "w", false, "w/g"); n != 2 {
		t.Fatalf("w's permitted requests: %d of 2 returned", n)
	}
	if !aaReq(func(ctx context.Context) error {
		_, err := root.Auth.RoleRevokePermission(ctx, aaRole, aaPrefix, aaEnd)
		return err
	}) {
		t.Fatal("RoleRevokePermission failed")
	}
	if !panics(func() { aaUse(w, "w", false, "w/y") }) {
		t.Fatal("aaUse did not panic on a refused user")
	}
	// w holds a role with no permission: UserGet's check is live too
	fires("w again", "", root, aaState{user: true, held: true, role: true, on: true})
	fires("a revoked role still held", "UserGet", root, aaState{user: true, role: true, on: true})
	fires("a permission missing", "RoleGet", root, aaState{user: true, held: true, role: true, perm: true, on: true})
	// a member that answers for a deleted user or role, or answers one who is no administrator: no real
	// etcd does, so these answers are made up (madeUp), each alone
	none := aaState{on: true}
	fires("a deleted user", "UserGet", &clientv3.Client{Auth: madeUp{Auth: root.Auth, lists: true, user: true}}, none)
	fires("a deleted role", "RoleGet", &clientv3.Client{Auth: madeUp{Auth: root.Auth, lists: true, role: true}}, none)
	if !aaReq(func(ctx context.Context) error { _, err := root.Auth.UserRevokeRole(ctx, aaUser, aaRole); return err }) {
		t.Fatal("UserRevokeRole failed")
	}
	if panics(func() { aaNotAdmin(w, "w") }) {
		t.Fatal("aaNotAdmin panicked on a user who is no administrator")
	}
	for i := range 4 {
		m := madeUp{Auth: w.Auth, userList: i == 0, roleList: i == 1, user: i == 2, role: i == 3}
		if !panics(func() { aaNotAdmin(&clientv3.Client{Auth: m}, "w") }) {
			t.Fatalf("aaNotAdmin did not panic on answer %d alone", i)
		}
	}
}

// madeUp is w's or root's Auth, some of whose answers are made up: lists, the lists of a state with no
// user but root and no role; the others, an empty success of the one request.
type madeUp struct {
	clientv3.Auth
	lists, userList, roleList, user, role bool
}

func (m madeUp) UserList(ctx context.Context) (*clientv3.AuthUserListResponse, error) {
	if m.lists {
		return &clientv3.AuthUserListResponse{Users: []string{"root"}}, nil
	}
	if m.userList {
		return &clientv3.AuthUserListResponse{}, nil
	}
	return m.Auth.UserList(ctx)
}

func (m madeUp) RoleList(ctx context.Context) (*clientv3.AuthRoleListResponse, error) {
	if m.lists || m.roleList {
		return &clientv3.AuthRoleListResponse{}, nil
	}
	return m.Auth.RoleList(ctx)
}

func (m madeUp) UserGet(ctx context.Context, name string) (*clientv3.AuthUserGetResponse, error) {
	if m.user {
		return &clientv3.AuthUserGetResponse{}, nil
	}
	if m.lists {
		return nil, context.Canceled
	}
	return m.Auth.UserGet(ctx, name)
}

func (m madeUp) RoleGet(ctx context.Context, role string) (*clientv3.AuthRoleGetResponse, error) {
	if m.role {
		return &clientv3.AuthRoleGetResponse{}, nil
	}
	if m.lists {
		return nil, context.Canceled
	}
	return m.Auth.RoleGet(ctx, role)
}

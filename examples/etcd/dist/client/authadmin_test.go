package client

import (
	"context"
	"fmt"
	"math/rand/v2"
	"os"
	"testing"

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
}

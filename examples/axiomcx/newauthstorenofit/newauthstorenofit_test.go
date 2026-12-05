// Package newauthstorenofit: Go checks for the axiom review notes/axiom-review/newauthstore-nofit.md
// (auth.NewAuthStore.wp_proof without authRecordsFit, #89). The disabled store's admin requests
// (the contract authReqContract of apply.isAuthStore at the mode off) on a real backend.
package newauthstorenofit

import (
	"os"
	"os/exec"
	"strings"
	"testing"

	"go.uber.org/zap"

	"go.etcd.io/etcd/api/v3/authpb"
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/server/v3/auth"
	"go.etcd.io/etcd/server/v3/storage/backend"
	betesting "go.etcd.io/etcd/server/v3/storage/backend/testing"
	"go.etcd.io/etcd/server/v3/storage/schema"
)

func newStore(t *testing.T) (auth.AuthStore, backend.Backend) {
	be, _ := betesting.NewDefaultTmpBackend(t)
	tp, err := auth.NewTokenProvider(zap.NewNop(), "simple", func(uint64) <-chan struct{} {
		c := make(chan struct{})
		close(c)
		return c
	}, 300)
	if err != nil {
		t.Fatal(err)
	}
	as := auth.NewAuthStore(zap.NewNop(), schema.NewAuthBackend(zap.NewNop(), be), tp, 4)
	if as.IsAuthEnabled() {
		t.Fatal("enabled")
	}
	return as, be
}

func panics(f func()) (p any) {
	defer func() { p = recover() }()
	f()
	return nil
}

// A nil request: authReqContract quantifies over every r : Loc, null included.
func TestNilRequestPanics(t *testing.T) {
	as, _ := newStore(t)
	for name, f := range map[string]func(){
		"UserGrantRole":       func() { as.UserGrantRole(nil) },
		"UserDelete":          func() { as.UserDelete(nil) },
		"RoleGrantPermission": func() { as.RoleGrantPermission(nil) },
		"RoleGet":             func() { as.RoleGet(nil) },
	} {
		p := panics(f)
		t.Logf("%s(nil): panic = %v", name, p)
		if p == nil {
			t.Errorf("%s(nil) did not panic", name)
		}
	}
}

// A role name that is not valid UTF-8, granted to a user: User.roles is a proto3 string.
func TestInvalidUTF8RolePanics(t *testing.T) {
	as, _ := newStore(t)
	if _, err := as.RoleAdd(&pb.AuthRoleAddRequest{Name: "\xff"}); err != nil {
		t.Fatal(err)
	}
	if _, err := as.UserAdd(&pb.AuthUserAddRequest{Name: "u",
		Options: &authpb.UserAddOptions{NoPassword: true}}); err != nil {
		t.Fatal(err)
	}
	p := panics(func() { as.UserGrantRole(&pb.AuthUserGrantRoleRequest{User: "u", Role: "\xff"}) })
	t.Logf("UserGrantRole(u, \\xff): panic = %v", p)
	if p == nil {
		t.Fatal("no panic")
	}
}

func bigEnabled(t *testing.T) {
	if os.Getenv("NEWAUTH_BIG") == "" {
		t.Skip("set NEWAUTH_BIG=1 (several GiB of memory)")
	}
}

// Role{Name: "r", KeyPermission: [{Key: L bytes}]} marshals to L+15 bytes for 2^28 <= L < 2^35.
// The pinned bbolt (908460147) refuses an entry (key plus value) above MaxAllocSize - 16 =
// 2^31 - 17 bytes (maxEntrySize, bucket.go:22,478): with the key "r", a value of 2^31 - 18 at most.
const maxValue = (1 << 31) - 18

func grantBig(as auth.AuthStore, l int) error {
	key := make([]byte, l)
	for i := range key {
		key[i] = 'a'
	}
	_, err := as.RoleGrantPermission(&pb.AuthRoleGrantPermissionRequest{Name: "r",
		Perm: &authpb.Permission{PermType: authpb.READ, Key: key}})
	return err
}

// A record above bbolt's MaxValueSize: the backend's put is fatal (exit status 1), no panic.
func TestHugeRecordFatal(t *testing.T) {
	bigEnabled(t)
	if os.Getenv("NEWAUTH_CHILD") == "1" {
		as, _ := newStore(t)
		if _, err := as.RoleAdd(&pb.AuthRoleAddRequest{Name: "r"}); err != nil {
			t.Fatal(err)
		}
		err := grantBig(as, maxValue-15+1)
		t.Fatalf("returned: %v", err)
		return
	}
	cmd := exec.Command(os.Args[0], "-test.run=^TestHugeRecordFatal$", "-test.v")
	cmd.Env = append(os.Environ(), "NEWAUTH_CHILD=1")
	out, err := cmd.CombinedOutput()
	t.Logf("child: err = %v\n%s", err, out)
	ee, ok := err.(*exec.ExitError)
	if !ok || ee.ExitCode() != 1 || strings.Contains(string(out), "panic") ||
		strings.Contains(string(out), "--- FAIL") {
		t.Fatalf("expected a fatal exit (status 1, no panic)")
	}
}

// A record at bbolt's bound exactly: put, committed, read back by every reader of records.
func TestHugeRecordAtBound(t *testing.T) {
	bigEnabled(t)
	as, be := newStore(t)
	if _, err := as.RoleAdd(&pb.AuthRoleAddRequest{Name: "r"}); err != nil {
		t.Fatal(err)
	}
	if _, err := as.UserAdd(&pb.AuthUserAddRequest{Name: "u",
		Options: &authpb.UserAddOptions{NoPassword: true}}); err != nil {
		t.Fatal(err)
	}
	if err := grantBig(as, maxValue-15); err != nil {
		t.Fatal(err)
	}
	be.ForceCommit()
	// refreshRangePermCache decodes the role through the user
	if _, err := as.UserGrantRole(&pb.AuthUserGrantRoleRequest{User: "u", Role: "r"}); err != nil {
		t.Fatal(err)
	}
	be.ForceCommit()
	resp, err := as.RoleGet(&pb.AuthRoleGetRequest{Role: "r"})
	if err != nil || len(resp.Perm) != 1 || len(resp.Perm[0].Key) != maxValue-15 {
		t.Fatalf("RoleGet: %v", err)
	}
	if !as.HasRole("u", "r") {
		t.Fatal("HasRole")
	}
	if _, err := as.RoleList(&pb.AuthRoleListRequest{}); err != nil {
		t.Fatal(err)
	}
	as.Recover(schema.NewAuthBackend(zap.NewNop(), be))
	if err := as.IsRangePermitted(&auth.AuthInfo{Username: "u", Revision: as.Revision()}, []byte("a"), nil); err != nil {
		t.Fatalf("IsRangePermitted (auth off): %v", err)
	}
	// one more permission on the role: its record goes over the bound, the put is fatal: not run
	t.Log("record at the bound: put, committed, decoded by RoleGet/HasRole/RoleList/Recover/refresh")
}

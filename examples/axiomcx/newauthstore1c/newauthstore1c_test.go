// Package newauthstore1c: Go checks for the axiom review notes/axiom-review/newauthstore-1c.md
// (auth.NewAuthStore.wp_proof as restated by #89 step 1c: srvRestRW carries authRecsOk of the
// writer's contents). Each test is a program the clauses as written claim does not panic, run
// against the real store and backend at the pins of etc/goose.py.
package newauthstore1c

import (
	"path/filepath"
	"testing"

	"go.uber.org/zap"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/server/v3/auth"
	"go.etcd.io/etcd/server/v3/storage/backend"
	"go.etcd.io/etcd/server/v3/storage/schema"
)

func newStore(t *testing.T) (auth.AuthStore, backend.Backend) {
	be := backend.NewDefaultBackend(zap.NewNop(), filepath.Join(t.TempDir(), "db"))
	t.Cleanup(func() { be.Close() })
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

// Attack A' (read view): authRecsOk is stated of the writer's contents (rbOwn's r), which the
// clauses' RW lends with a write possibly pending (rbOwn = rbPart γ ⊤ r, ∃ F). UserGet, RoleGet
// (and UserList) read through a ReadTx (schema.GetUser, GetRole, GetAllUsers), which sees the read
// buffer and bolt's last commit, not the pending writes. A holder of the right puts garbage, unlocks
// (writeback into the read buffer, no commit: no delete pending, below the batch limit), locks
// again and overwrites (or deletes) it, and keeps the batch lock: the writer's contents are well
// formed (authRecsOk holds, srvRestRW is formed), the read view is not.
func TestReadViewGarbageUnderHeldLock(t *testing.T) {
	type tc struct {
		bucket backend.Bucket
		key    string
		good   []byte // nil: delete instead
		call   func(as auth.AuthStore)
	}
	goodUser := []byte{0x0a, 0x01, 'u'} // authpb.User{Name: "u"}
	goodRole := []byte{0x0a, 0x01, 'r'} // authpb.Role{Name: "r"}
	cases := map[string]tc{
		"UserGet/overwrite": {schema.AuthUsers, "u", goodUser,
			func(as auth.AuthStore) { as.UserGet(&pb.AuthUserGetRequest{Name: "u"}) }},
		"UserGet/delete": {schema.AuthUsers, "u", nil,
			func(as auth.AuthStore) { as.UserGet(&pb.AuthUserGetRequest{Name: "u"}) }},
		"UserList/overwrite": {schema.AuthUsers, "u", goodUser,
			func(as auth.AuthStore) { as.UserList(&pb.AuthUserListRequest{}) }},
		"RoleGet/overwrite": {schema.AuthRoles, "r", goodRole,
			func(as auth.AuthStore) { as.RoleGet(&pb.AuthRoleGetRequest{Role: "r"}) }},
		"RoleGet/delete": {schema.AuthRoles, "r", nil,
			func(as auth.AuthStore) { as.RoleGet(&pb.AuthRoleGetRequest{Role: "r"}) }},
	}
	for name, c := range cases {
		as, be := newStore(t)
		// authApplyOk's backend: a frozen non-nil post-lock hook (here a no-op)
		be.SetTxPostLockInsideApplyHook(func() {})
		tx := be.BatchTx()
		tx.LockInsideApply()
		tx.UnsafePut(c.bucket, []byte(c.key), []byte{0xff})
		tx.Unlock() // writeback: the read buffer holds the garbage; no commit
		tx.LockInsideApply()
		if c.good != nil {
			tx.UnsafePut(c.bucket, []byte(c.key), c.good)
		} else {
			tx.UnsafeDelete(c.bucket, []byte(c.key))
		}
		// the writer's contents are well formed here; the batch lock is held
		p := panics(func() { c.call(as) })
		tx.Unlock()
		t.Logf("%s: panic = %v", name, p)
		if p == nil {
			t.Errorf("%s: no panic", name)
		}
	}
}

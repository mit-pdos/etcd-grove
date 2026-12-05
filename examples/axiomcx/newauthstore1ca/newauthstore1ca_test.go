// Package newauthstore1ca: Go checks for the axiom review notes/axiom-review/newauthstore-1c-a.md
// (auth.NewAuthStore.wp_proof as restated by #89 step 1c-A: srvRestRW holds the auth buckets idle,
// backend.rbOwnIn, and decodable, authRecsOk). Run against the real store and backend at the pins of
// etc/goose.py (GOTOOLCHAIN=go1.27.3).
//
// Two kinds of test:
//   - controls (must not panic): what the restated text claims, checked in Go. After every session
//     that ends in Unlock the auth buckets are "idle", and the read view (a ReadTx, what UserGet,
//     UserList and RoleGet read) must equal the writer's view (the BatchTx), whatever the history
//     (garbage committed or only written back, deletes, bucket delete and re-create); every auth
//     method etcd runs under the lens, success and error returns, ends idle.
//   - attacks that panic in Go and are excluded by a premise outside the axiom (named in each).
package newauthstore1ca

import (
	"bytes"
	"fmt"
	"path/filepath"
	"testing"

	"go.uber.org/zap"
	"go.uber.org/zap/zapcore"

	"go.etcd.io/etcd/api/v3/authpb"
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/server/v3/auth"
	"go.etcd.io/etcd/server/v3/storage/backend"
	"go.etcd.io/etcd/server/v3/storage/schema"
	"google.golang.org/protobuf/proto"
)

var (
	goodUser = []byte{0x0a, 0x01, 'u'} // authpb.User{Name: "u"}
	goodRole = []byte{0x0a, 0x01, 'r'} // authpb.Role{Name: "r"}
	garbage  = []byte{0xff}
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
	// authApplyOk's backend: a frozen non-nil post-lock hook (here a no-op)
	be.SetTxPostLockInsideApplyHook(func() {})
	return as, be
}

func panics(f func()) (p any) {
	defer func() { p = recover() }()
	f()
	return nil
}

type kv struct{ k, v string }

func dump(f func(func(k, v []byte) error) error) []kv {
	var out []kv
	f(func(k, v []byte) error {
		out = append(out, kv{string(k), string(v)})
		return nil
	})
	return out
}

// readView: what a ReadTx begun now sees of bucket b (UserGet/UserList/RoleGet read through one).
func readView(be backend.Backend, b backend.Bucket) []kv {
	rt := be.ReadTx()
	rt.RLock()
	defer rt.RUnlock()
	return dump(func(v func(k, v []byte) error) error { return rt.UnsafeForEach(b, v) })
}

// readGet: a ReadTx's single-key read (UnsafeRange, endKey nil), as unsafeGetUser/unsafeGetRole.
func readGet(be backend.Backend, b backend.Bucket, k string) []byte {
	rt := be.ReadTx()
	rt.RLock()
	defer rt.RUnlock()
	_, vs := rt.UnsafeRange(b, []byte(k), nil, 0)
	if len(vs) == 0 {
		return nil
	}
	return vs[0]
}

// writerView: the writer's contents (the batch tx's bolt write tx), the model's r.
func writerView(be backend.Backend, b backend.Bucket) []kv {
	tx := be.BatchTx()
	tx.Lock()
	defer tx.Unlock()
	return dump(func(v func(k, v []byte) error) error { return tx.UnsafeForEach(b, v) })
}

func sameViews(t *testing.T, be backend.Backend, label string) {
	t.Helper()
	for _, b := range []backend.Bucket{schema.AuthUsers, schema.AuthRoles, schema.Auth} {
		r, w := readView(be, b), writerView(be, b)
		if fmt.Sprint(r) != fmt.Sprint(w) {
			t.Errorf("%s: bucket %s: read view %q, writer %q", label, b, r, w)
		}
		for _, e := range w {
			if got := readGet(be, b, e.k); !bytes.Equal(got, []byte(e.v)) {
				t.Errorf("%s: bucket %s key %q: ReadTx UnsafeRange %q, writer %q", label, b, e.k, got, e.v)
			}
		}
	}
}

func readersOk(t *testing.T, as auth.AuthStore, label string) {
	t.Helper()
	for name, f := range map[string]func(){
		"UserGet":  func() { as.UserGet(&pb.AuthUserGetRequest{Name: "u"}) },
		"UserList": func() { as.UserList(&pb.AuthUserListRequest{}) },
		"RoleGet":  func() { as.RoleGet(&pb.AuthRoleGetRequest{Role: "r"}) },
		"RoleList": func() { as.RoleList(&pb.AuthRoleListRequest{}) },
	} {
		if p := panics(f); p != nil {
			t.Errorf("%s: %s panicked: %v", label, name, p)
		}
	}
}

// Control 1 (the refutation of 1c, now excluded; write-back versus commit): garbage reaches the
// read buffer (written back, not committed) or bolt (committed), then is overwritten, deleted, or
// its bucket deleted and re-created, in a later session that ENDS IN Unlock (rbOwnIn: idle). The
// read view must then equal the writer's, and the readers must not panic.
func TestIdleAfterUnlockReadViewIsWriter(t *testing.T) {
	type fix func(tx backend.BatchTx, b backend.Bucket, k string, good []byte)
	fixes := map[string]fix{
		"overwrite": func(tx backend.BatchTx, b backend.Bucket, k string, good []byte) {
			tx.UnsafePut(b, []byte(k), good)
		},
		"delete": func(tx backend.BatchTx, b backend.Bucket, k string, _ []byte) {
			tx.UnsafeDelete(b, []byte(k))
		},
		"delete+put": func(tx backend.BatchTx, b backend.Bucket, k string, good []byte) {
			tx.UnsafeDelete(b, []byte(k))
			tx.UnsafePut(b, []byte(k), good)
		},
		"put+delete": func(tx backend.BatchTx, b backend.Bucket, k string, good []byte) {
			tx.UnsafePut(b, []byte(k), good)
			tx.UnsafeDelete(b, []byte(k))
		},
		"deleteBucket+create": func(tx backend.BatchTx, b backend.Bucket, _ string, _ []byte) {
			tx.UnsafeDeleteBucket(b)
			tx.UnsafeCreateBucket(b)
		},
		"deleteBucket+create+put": func(tx backend.BatchTx, b backend.Bucket, k string, good []byte) {
			tx.UnsafeDeleteBucket(b)
			tx.UnsafeCreateBucket(b)
			tx.UnsafePut(b, []byte(k), good)
		},
	}
	for _, commit := range []bool{false, true} {
		for _, bk := range []struct {
			b    backend.Bucket
			k    string
			good []byte
		}{{schema.AuthUsers, "u", goodUser}, {schema.AuthRoles, "r", goodRole}} {
			for fname, f := range fixes {
				label := fmt.Sprintf("%s/%s/commit=%v", bk.b, fname, commit)
				as, be := newStore(t)
				tx := be.BatchTx()
				tx.LockInsideApply()
				tx.UnsafePut(bk.b, []byte(bk.k), garbage)
				tx.Unlock()
				if commit {
					be.ForceCommit()
				}
				tx.LockInsideApply()
				f(tx, bk.b, bk.k, bk.good)
				tx.Unlock() // idle again
				sameViews(t, be, label)
				readersOk(t, as, label)
			}
		}
	}
}

// Control 2: the batch lock held with no write to the auth buckets pending (rbOwnIn of them can be
// formed: the session wrote only another bucket): the ReadTx readers see the writer's records.
func TestHeldLockIdleAuthReadersOk(t *testing.T) {
	as, be := newStore(t)
	if _, err := as.RoleAdd(&pb.AuthRoleAddRequest{Name: "r"}); err != nil {
		t.Fatal(err)
	}
	if _, err := as.UserAdd(&pb.AuthUserAddRequest{Name: "u", Options: &authpb.UserAddOptions{NoPassword: true}}); err != nil {
		t.Fatal(err)
	}
	other := schema.Alarm
	tx := be.BatchTx()
	tx.LockInsideApply()
	tx.UnsafeCreateBucket(other)
	tx.UnsafePut(other, []byte("x"), garbage)
	for name, f := range map[string]func(){
		"UserGet":  func() { as.UserGet(&pb.AuthUserGetRequest{Name: "u"}) },
		"UserList": func() { as.UserList(&pb.AuthUserListRequest{}) },
		"RoleGet":  func() { as.RoleGet(&pb.AuthRoleGetRequest{Role: "r"}) },
	} {
		if p := panics(f); p != nil {
			t.Errorf("%s under a held lock, auth idle: %v", name, p)
		}
	}
	tx.Unlock()
}

// Control 3 (the return path): every auth method the server runs under the lens (authApplierV3 in
// the mode off), on success and on each error return, leaves the auth buckets idle: after the call
// the read view equals the writer's, and the readers do not panic.
func TestEveryMethodEndsIdle(t *testing.T) {
	as, be := newStore(t)
	perm := &authpb.Permission{PermType: authpb.READWRITE, Key: []byte("k"), RangeEnd: []byte("l")}
	steps := []struct {
		name string
		f    func() error
	}{
		{"RoleAdd r", func() error { _, e := as.RoleAdd(&pb.AuthRoleAddRequest{Name: "r"}); return e }},
		{"RoleAdd r (exists)", func() error { _, e := as.RoleAdd(&pb.AuthRoleAddRequest{Name: "r"}); return e }},
		{"RoleAdd r2", func() error { _, e := as.RoleAdd(&pb.AuthRoleAddRequest{Name: "r2"}); return e }},
		{"UserAdd u", func() error {
			_, e := as.UserAdd(&pb.AuthUserAddRequest{Name: "u", Options: &authpb.UserAddOptions{NoPassword: true}})
			return e
		}},
		{"UserAdd u (exists)", func() error {
			_, e := as.UserAdd(&pb.AuthUserAddRequest{Name: "u", Options: &authpb.UserAddOptions{NoPassword: true}})
			return e
		}},
		{"UserAdd v (hashed password, nil options: error)", func() error {
			_, e := as.UserAdd(&pb.AuthUserAddRequest{Name: "v", HashedPassword: "x"})
			return e
		}},
		{"UserAdd w (no password, nil options)", func() error { _, e := as.UserAdd(&pb.AuthUserAddRequest{Name: "w"}); return e }},
		{"UserGrantRole u r", func() error { _, e := as.UserGrantRole(&pb.AuthUserGrantRoleRequest{User: "u", Role: "r"}); return e }},
		{"UserGrantRole u r (again)", func() error { _, e := as.UserGrantRole(&pb.AuthUserGrantRoleRequest{User: "u", Role: "r"}); return e }},
		{"UserGrantRole u r2", func() error { _, e := as.UserGrantRole(&pb.AuthUserGrantRoleRequest{User: "u", Role: "r2"}); return e }},
		{"UserGrantRole x r (no user)", func() error { _, e := as.UserGrantRole(&pb.AuthUserGrantRoleRequest{User: "x", Role: "r"}); return e }},
		{"UserGrantRole u nope (no role)", func() error {
			_, e := as.UserGrantRole(&pb.AuthUserGrantRoleRequest{User: "u", Role: "nope"})
			return e
		}},
		{"UserGrantRole v root", func() error {
			_, e := as.UserGrantRole(&pb.AuthUserGrantRoleRequest{User: "v", Role: "root"})
			return e
		}},
		{"RoleGrantPermission r", func() error {
			_, e := as.RoleGrantPermission(&pb.AuthRoleGrantPermissionRequest{Name: "r", Perm: perm})
			return e
		}},
		{"RoleGrantPermission r (nil perm)", func() error {
			_, e := as.RoleGrantPermission(&pb.AuthRoleGrantPermissionRequest{Name: "r"})
			return e
		}},
		{"RoleGrantPermission nope", func() error {
			_, e := as.RoleGrantPermission(&pb.AuthRoleGrantPermissionRequest{Name: "nope", Perm: perm})
			return e
		}},
		{"RoleGrantPermission r (odd type)", func() error {
			_, e := as.RoleGrantPermission(&pb.AuthRoleGrantPermissionRequest{Name: "r",
				Perm: &authpb.Permission{PermType: 7, Key: []byte{0xff}}})
			return e
		}},
		{"RoleGrantPermission r (inverted range)", func() error {
			_, e := as.RoleGrantPermission(&pb.AuthRoleGrantPermissionRequest{Name: "r",
				Perm: &authpb.Permission{PermType: authpb.READ, Key: []byte("z"), RangeEnd: []byte("a")}})
			return e
		}},
		{"RoleGrantPermission r (empty key, range end \\x00)", func() error {
			_, e := as.RoleGrantPermission(&pb.AuthRoleGrantPermissionRequest{Name: "r",
				Perm: &authpb.Permission{PermType: authpb.WRITE, RangeEnd: []byte{0}}})
			return e
		}},
		{"RoleRevokePermission r k l", func() error {
			_, e := as.RoleRevokePermission(&pb.AuthRoleRevokePermissionRequest{Role: "r", Key: []byte("k"), RangeEnd: []byte("l")})
			return e
		}},
		{"RoleRevokePermission r k l (gone)", func() error {
			_, e := as.RoleRevokePermission(&pb.AuthRoleRevokePermissionRequest{Role: "r", Key: []byte("k"), RangeEnd: []byte("l")})
			return e
		}},
		{"RoleRevokePermission nope", func() error {
			_, e := as.RoleRevokePermission(&pb.AuthRoleRevokePermissionRequest{Role: "nope", Key: []byte("k")})
			return e
		}},
		{"UserChangePassword u", func() error {
			_, e := as.UserChangePassword(&pb.AuthUserChangePasswordRequest{Name: "u", HashedPassword: "y"})
			return e
		}},
		{"UserChangePassword x (no user)", func() error {
			_, e := as.UserChangePassword(&pb.AuthUserChangePasswordRequest{Name: "x", HashedPassword: "y"})
			return e
		}},
		{"UserRevokeRole u r2", func() error {
			_, e := as.UserRevokeRole(&pb.AuthUserRevokeRoleRequest{Name: "u", Role: "r2"})
			return e
		}},
		{"UserRevokeRole u r2 (not granted)", func() error {
			_, e := as.UserRevokeRole(&pb.AuthUserRevokeRoleRequest{Name: "u", Role: "r2"})
			return e
		}},
		{"UserRevokeRole x r (no user)", func() error { _, e := as.UserRevokeRole(&pb.AuthUserRevokeRoleRequest{Name: "x", Role: "r"}); return e }},
		{"UserGet u", func() error { _, e := as.UserGet(&pb.AuthUserGetRequest{Name: "u"}); return e }},
		{"UserGet x (no user)", func() error { _, e := as.UserGet(&pb.AuthUserGetRequest{Name: "x"}); return e }},
		{"UserList", func() error { _, e := as.UserList(&pb.AuthUserListRequest{}); return e }},
		{"RoleGet r", func() error { _, e := as.RoleGet(&pb.AuthRoleGetRequest{Role: "r"}); return e }},
		{"RoleGet root", func() error { _, e := as.RoleGet(&pb.AuthRoleGetRequest{Role: "root"}); return e }},
		{"RoleGet nope", func() error { _, e := as.RoleGet(&pb.AuthRoleGetRequest{Role: "nope"}); return e }},
		{"RoleList", func() error { _, e := as.RoleList(&pb.AuthRoleListRequest{}); return e }},
		{"RoleDelete r (held by u)", func() error { _, e := as.RoleDelete(&pb.AuthRoleDeleteRequest{Role: "r"}); return e }},
		{"RoleDelete r (gone)", func() error { _, e := as.RoleDelete(&pb.AuthRoleDeleteRequest{Role: "r"}); return e }},
		{"RoleDelete root", func() error { _, e := as.RoleDelete(&pb.AuthRoleDeleteRequest{Role: "root"}); return e }},
		{"UserDelete w", func() error { _, e := as.UserDelete(&pb.AuthUserDeleteRequest{Name: "w"}); return e }},
		{"UserDelete v (no user)", func() error { _, e := as.UserDelete(&pb.AuthUserDeleteRequest{Name: "v"}); return e }},
		{"UserDelete u", func() error { _, e := as.UserDelete(&pb.AuthUserDeleteRequest{Name: "u"}); return e }},
	}
	for _, s := range steps {
		var err error
		if p := panics(func() { err = s.f() }); p != nil {
			t.Errorf("%s: panicked: %v", s.name, p)
			continue
		}
		t.Logf("%s: err = %v", s.name, err)
		sameViews(t, be, s.name)
		readersOk(t, as, s.name)
	}
}

// Attack (excluded by backend.batchTxBuffered.UnsafeSeqPut.spec's `P.RB bi.name = false`, outside
// the axiom): UnsafeSeqPut does not dedupe the write buffer at writeback (tx_buffer.go:101-104,
// :218-220), so two seq puts of one key in one session leave both in the read buffer, oldest first,
// and bucketBuffer.Range returns the oldest (sort.Search). The writer's contents (bolt) hold the
// newest: idle and decodable, yet the read view is garbage. Panics in Go; the backend's spec refuses
// a seq put into a tracked bucket (the auth buckets are tracked), and etcd seq-puts only `key`.
func TestSeqPutDuplicateReadView(t *testing.T) {
	as, be := newStore(t)
	tx := be.BatchTx()
	tx.LockInsideApply()
	tx.UnsafeSeqPut(schema.AuthUsers, []byte("u"), garbage)
	tx.UnsafeSeqPut(schema.AuthUsers, []byte("u"), goodUser)
	tx.Unlock()
	w := writerView(be, schema.AuthUsers)
	t.Logf("writer %q, read view %q, ReadTx get %q", w, readView(be, schema.AuthUsers), readGet(be, schema.AuthUsers, "u"))
	p := panics(func() { as.UserGet(&pb.AuthUserGetRequest{Name: "u"}) })
	t.Logf("UserGet: panic = %v", p)
	if p == nil {
		t.Errorf("no panic")
	}
}

// Info (not a counterexample: lg.Fatal, os.Exit in Go, zap.Logger.Fatal's post False in the model):
// authRecsOk does not tie a user record's Name to its key. A holder of the right puts, under the key
// "u", proto.Marshal of authpb.User{Name: ""} (userEncode of a record, so authRecsOk holds), and
// unlocks (idle). UserGrantRole{User: "u"} decodes it and puts the updated record under user.Name,
// the empty key: bbolt's ErrKeyRequired, the backend's lg.Fatal("failed to write to a bucket")
// (batch_tx.go:183-188). Run here with a fatal hook that panics, to show the path is reached.
func TestNameKeyMismatchFatal(t *testing.T) {
	lg := zap.NewNop().WithOptions(zap.WithFatalHook(zapcore.WriteThenPanic))
	be := backend.NewDefaultBackend(lg, filepath.Join(t.TempDir(), "db"))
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
	be.SetTxPostLockInsideApplyHook(func() {})
	if _, err := as.RoleAdd(&pb.AuthRoleAddRequest{Name: "r"}); err != nil {
		t.Fatal(err)
	}
	tx := be.BatchTx()
	tx.LockInsideApply()
	tx.UnsafePut(schema.AuthUsers, []byte("u"), []byte{}) // proto.Marshal(&authpb.User{}): empty
	tx.Unlock()
	sameViews(t, be, "after put")
	p := panics(func() { as.UserGrantRole(&pb.AuthUserGrantRoleRequest{User: "u", Role: "r"}) })
	t.Logf("UserGrantRole: panic (fatal hook) = %v", p)
	if p == nil {
		t.Errorf("no fatal")
	}
}

// Attack 10: a role record written raw (decodable, so authRecsOk holds) whose permissions the store
// would refuse (inverted range, empty key, range end "\x00" on an empty key, an unknown type), then a
// write clause that rebuilds the range-permission cache (refreshRangePermCache → getMergedPerms →
// adt.IntervalTree.Insert) and the permission checks' readers.
func TestRawOddPermissionsNoPanic(t *testing.T) {
	as, be := newStore(t)
	role := &authpb.Role{Name: []byte("r"), KeyPermission: []*authpb.Permission{
		{PermType: authpb.READ, Key: []byte("z"), RangeEnd: []byte("a")},
		{PermType: authpb.WRITE, Key: nil, RangeEnd: []byte{0}},
		{PermType: authpb.READWRITE, Key: nil, RangeEnd: nil},
		{PermType: authpb.READWRITE, Key: []byte("k"), RangeEnd: []byte("k")},
		{PermType: 9, Key: []byte("q")},
	}}
	b, err := proto.Marshal(role)
	if err != nil {
		t.Fatal(err)
	}
	tx := be.BatchTx()
	tx.LockInsideApply()
	tx.UnsafePut(schema.AuthRoles, []byte("r"), b)
	tx.Unlock()
	steps := []struct {
		name string
		f    func() error
	}{
		{"UserAdd", func() error {
			_, e := as.UserAdd(&pb.AuthUserAddRequest{Name: "u", Options: &authpb.UserAddOptions{NoPassword: true}})
			return e
		}},
		{"UserGrantRole", func() error { _, e := as.UserGrantRole(&pb.AuthUserGrantRoleRequest{User: "u", Role: "r"}); return e }},
		{"RoleGet", func() error { _, e := as.RoleGet(&pb.AuthRoleGetRequest{Role: "r"}); return e }},
		{"RoleRevokePermission", func() error {
			_, e := as.RoleRevokePermission(&pb.AuthRoleRevokePermissionRequest{Role: "r", Key: []byte("z"), RangeEnd: []byte("a")})
			return e
		}},
		{"UserChangePassword", func() error {
			_, e := as.UserChangePassword(&pb.AuthUserChangePasswordRequest{Name: "u", HashedPassword: "y"})
			return e
		}},
		{"RoleDelete", func() error { _, e := as.RoleDelete(&pb.AuthRoleDeleteRequest{Role: "r"}); return e }},
	}
	for _, s := range steps {
		var err error
		if p := panics(func() { err = s.f() }); p != nil {
			t.Errorf("%s: panicked: %v", s.name, p)
			continue
		}
		t.Logf("%s: err = %v", s.name, err)
	}
}

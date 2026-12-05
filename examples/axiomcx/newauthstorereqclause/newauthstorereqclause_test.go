// Package newauthstorereqclause: Go checks for the axiom review
// notes/axiom-review/newauthstore-reqclause.md (auth.NewAuthStore.wp_proof's off-mode contract
// apply.isAuthStore, after #89 step 1b narrowed the admin request clauses to the request models).
// Each test is a program the clauses as written (2026-12-05, branch i89-authclause) claim does not
// panic, run against the real store and backend at the pins of etc/goose.py.
package newauthstorereqclause

import (
	"path/filepath"
	"testing"
	"unicode/utf8"

	"go.uber.org/zap"

	"go.etcd.io/etcd/api/v3/authpb"
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/server/v3/auth"
	"go.etcd.io/etcd/server/v3/storage/backend"
	"go.etcd.io/etcd/server/v3/storage/schema"
)

// A fresh backend (not closed by the test framework: TestHasRoleAfterClosePanics closes it) and
// a disabled auth store over it, as the server builds them.
func newStore(t *testing.T) (auth.AuthStore, backend.Backend) {
	be := backend.NewDefaultBackend(zap.NewNop(), filepath.Join(t.TempDir(), "db"))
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

// rawPut writes v under k in bucket b through the backend's own batch transaction: what a holder
// of the tracked buckets' client half (srvRestRW, which the clauses' RW lends and gets back at any
// contents) may do between two calls (backend.batchTxBuffered.UnsafePut.spec: any value).
func rawPut(be backend.Backend, b backend.Bucket, k string, v []byte) {
	tx := be.BatchTx()
	tx.LockInsideApply()
	tx.UnsafePut(b, []byte(k), v)
	tx.Unlock()
	be.ForceCommit()
}

// Attack A: a user record that does not decode. RW = srvRestRW ∗ authBeOn says nothing of the
// auth buckets' contents (∃ r, rbOwn γB r ∗ ⌜restPresent r⌝), so a program may put any bytes
// there; every reader of user records then lg.Panics (schema.unsafeGetUser/unsafeGetAllUsers).
func TestUndecodableUserRecordPanics(t *testing.T) {
	// (1) not a protobuf message; (2) a well-formed User whose roles (field 3, proto3 string) hold
	// "\xff": the record UserGrantRole's new utf8Valid premise was meant to exclude, written directly.
	recs := map[string][]byte{
		"garbage":     {0xff},
		"badUtf8Role": {0x0a, 0x01, 'u', 0x1a, 0x01, 0xff},
	}
	for rname, rec := range recs {
		calls := map[string]func(auth.AuthStore){
			"UserGet":       func(as auth.AuthStore) { as.UserGet(&pb.AuthUserGetRequest{Name: "u"}) },
			"UserDelete":    func(as auth.AuthStore) { as.UserDelete(&pb.AuthUserDeleteRequest{Name: "u"}) },
			"UserList(nil)": func(as auth.AuthStore) { as.UserList(nil) },
			"UserRevokeRole": func(as auth.AuthStore) {
				as.UserRevokeRole(&pb.AuthUserRevokeRoleRequest{Name: "u", Role: "r"})
			},
			"UserChangePassword": func(as auth.AuthStore) {
				as.UserChangePassword(&pb.AuthUserChangePasswordRequest{Name: "u", Password: "p"})
			},
			"UserGrantRole(root)": func(as auth.AuthStore) {
				as.UserGrantRole(&pb.AuthUserGrantRoleRequest{User: "u", Role: "root"})
			},
			"HasRole": func(as auth.AuthStore) { as.HasRole("u", "r") },
			// another user's UserAdd: its write refreshes the permission cache over every user
			"UserAdd(v)": func(as auth.AuthStore) {
				as.UserAdd(&pb.AuthUserAddRequest{Name: "v", Options: &authpb.UserAddOptions{NoPassword: true}})
			},
		}
		for cname, call := range calls {
			as, be := newStore(t)
			rawPut(be, schema.AuthUsers, "u", rec)
			p := panics(func() { call(as) })
			t.Logf("%s record, %s: panic = %v", rname, cname, p)
			if p == nil {
				t.Errorf("%s record, %s: no panic", rname, cname)
			}
		}
	}
}

// Attack A for roles: a role record that does not decode (schema.unsafeGetRole/unsafeGetAllRoles).
func TestUndecodableRoleRecordPanics(t *testing.T) {
	calls := map[string]func(auth.AuthStore){
		"RoleGet":       func(as auth.AuthStore) { as.RoleGet(&pb.AuthRoleGetRequest{Role: "r"}) },
		"RoleList(nil)": func(as auth.AuthStore) { as.RoleList(nil) },
		"RoleDelete":    func(as auth.AuthStore) { as.RoleDelete(&pb.AuthRoleDeleteRequest{Role: "r"}) },
		"RoleAdd(r)":    func(as auth.AuthStore) { as.RoleAdd(&pb.AuthRoleAddRequest{Name: "r"}) },
		"RoleGrantPermission": func(as auth.AuthStore) {
			as.RoleGrantPermission(&pb.AuthRoleGrantPermissionRequest{Name: "r",
				Perm: &authpb.Permission{Key: []byte("a"), PermType: authpb.READ}})
		},
	}
	for cname, call := range calls {
		as, be := newStore(t)
		rawPut(be, schema.AuthRoles, "r", []byte{0xff})
		p := panics(func() { call(as) })
		t.Logf("garbage role record, %s: panic = %v", cname, p)
		if p == nil {
			t.Errorf("%s: no panic", cname)
		}
	}
}

// Attack B: HasRole's clause takes only ⌜adminAdmitted M⌝ (no csContractA for the hook f, no
// write-back token, no reader token): HasRole locks the batch transaction with LockInsideApply,
// which runs the post-lock hook, any frozen non-nil f of authApplyOk.
func TestHasRoleRunsHookPanics(t *testing.T) {
	as, be := newStore(t)
	be.SetTxPostLockInsideApplyHook(func() { panic("post-lock hook") })
	p := panics(func() { as.HasRole("u", "r") })
	t.Logf("HasRole with a panicking hook: panic = %v", p)
	if p != "post-lock hook" {
		t.Fatalf("panic = %v", p)
	}
}

// Attack C: HasRole's clause holds no share of the backend's open token (bOpen), so it is
// claimed after the backend is closed too: the batch transaction's bolt tx is nil then.
func TestHasRoleAfterClosePanics(t *testing.T) {
	as, be := newStore(t)
	if err := be.Close(); err != nil {
		t.Fatal(err)
	}
	p := panics(func() { as.HasRole("u", "r") })
	t.Logf("HasRole after Close: panic = %v", p)
	if p == nil {
		t.Fatal("no panic")
	}
}

// Not an attack: UserList(nil), RoleList(nil) (Is = True) do not read the request.
func TestListNilOk(t *testing.T) {
	as, _ := newStore(t)
	if p := panics(func() {
		if _, err := as.UserList(nil); err != nil {
			t.Fatal(err)
		}
		if _, err := as.RoleList(nil); err != nil {
			t.Fatal(err)
		}
	}); p != nil {
		t.Fatalf("panic = %v", p)
	}
}

// Not an attack: the clauses' own writers keep the records decodable, invalid UTF-8 in every
// bytes field (User.name, password; Role.name; Permission.key, range_end) included; only
// User.roles is a string, reached only by UserGrantRole (now utf8Valid) or by copying
// (UserChangePassword, UserRevokeRole, RoleDelete).
func TestNonUTF8BytesFieldsOk(t *testing.T) {
	as, _ := newStore(t)
	steps := []func() error{
		func() error { _, e := as.RoleAdd(&pb.AuthRoleAddRequest{Name: "\xff"}); return e },
		func() error { _, e := as.RoleAdd(&pb.AuthRoleAddRequest{Name: "ok"}); return e },
		func() error {
			_, e := as.UserAdd(&pb.AuthUserAddRequest{Name: "\xfe", Password: "\xfd"})
			return e
		},
		func() error {
			_, e := as.UserGrantRole(&pb.AuthUserGrantRoleRequest{User: "\xfe", Role: "ok"})
			return e
		},
		func() error {
			_, e := as.RoleGrantPermission(&pb.AuthRoleGrantPermissionRequest{Name: "\xff",
				Perm: &authpb.Permission{Key: []byte("\xff"), RangeEnd: []byte("\xff\xff"), PermType: 7}})
			return e
		},
		func() error {
			_, e := as.UserChangePassword(&pb.AuthUserChangePasswordRequest{Name: "\xfe", Password: "\xfc"})
			return e
		},
		func() error {
			_, e := as.RoleDelete(&pb.AuthRoleDeleteRequest{Role: "ok"})
			return e
		},
		func() error { _, e := as.UserList(nil); return e },
		func() error { _, e := as.RoleList(nil); return e },
		func() error { _, e := as.UserGet(&pb.AuthUserGetRequest{Name: "\xfe"}); return e },
		func() error { _, e := as.RoleGet(&pb.AuthRoleGetRequest{Role: "\xff"}); return e },
	}
	for i, s := range steps {
		var err error
		if p := panics(func() { err = s() }); p != nil {
			t.Fatalf("step %d: panic = %v", i, p)
		}
		if err != nil {
			t.Fatalf("step %d: %v", i, err)
		}
	}
}

// The Lean utf8ValidB (Proof/unicode/utf8/Valid.lean), transcribed, against Go's utf8.Valid
// (what protobuf-go checks): every string of length <= 3 and every 4-byte string starting at a
// lead byte >= 0xf0 followed by bytes from a covering set.
func leanUtf8Lead(n int) (int, int, int, bool) {
	switch {
	case 0xC2 <= n && n <= 0xDF:
		return 1, 0x80, 0xBF, true
	case n == 0xE0:
		return 2, 0xA0, 0xBF, true
	case 0xE1 <= n && n <= 0xEC:
		return 2, 0x80, 0xBF, true
	case n == 0xED:
		return 2, 0x80, 0x9F, true
	case 0xEE <= n && n <= 0xEF:
		return 2, 0x80, 0xBF, true
	case n == 0xF0:
		return 3, 0x90, 0xBF, true
	case 0xF1 <= n && n <= 0xF3:
		return 3, 0x80, 0xBF, true
	case n == 0xF4:
		return 3, 0x80, 0x8F, true
	}
	return 0, 0, 0, false
}

func leanUtf8Valid(b []byte) bool {
	for len(b) > 0 {
		c := int(b[0])
		if c < 0x80 {
			b = b[1:]
			continue
		}
		k, lo, hi, ok := leanUtf8Lead(c)
		if !ok || len(b) < k+1 {
			return false
		}
		if int(b[1]) < lo || int(b[1]) > hi {
			return false
		}
		for j := 2; j <= k; j++ {
			if b[j] < 0x80 || b[j] > 0xBF {
				return false
			}
		}
		b = b[k+1:]
	}
	return true
}

func TestLeanUtf8MatchesGo(t *testing.T) {
	n := 0
	check := func(b []byte) {
		n++
		if leanUtf8Valid(b) != utf8.Valid(b) {
			t.Fatalf("%x: lean %v go %v", b, leanUtf8Valid(b), utf8.Valid(b))
		}
	}
	check(nil)
	for a := 0; a < 256; a++ {
		check([]byte{byte(a)})
		for b := 0; b < 256; b++ {
			check([]byte{byte(a), byte(b)})
			for c := 0; c < 256; c++ {
				check([]byte{byte(a), byte(b), byte(c)})
			}
		}
	}
	edge := []byte{0x00, 0x7f, 0x80, 0x8f, 0x90, 0x9f, 0xa0, 0xbf, 0xc0, 0xff}
	for a := 0xf0; a < 256; a++ {
		for _, b := range edge {
			for _, c := range edge {
				for _, d := range edge {
					check([]byte{byte(a), b, c, d})
				}
			}
		}
	}
	t.Logf("%d strings agree", n)
}

// A non-nil TokenProvider built outside package auth: the interface's methods are unexported, but
// a struct embedding the interface has them (promoted). NewAuthStore's premise on tp is only
// ⌜tp ≠ GoInterface.nil⌝.
type wrappedTP struct{ auth.TokenProvider }

// Attack D: UserDelete and UserChangePassword of an existing user call
// as.tokenProvider.invalidateUser unconditionally (store.go:492, :534), auth disabled or not.
func TestEmbeddedNilTokenProviderPanics(t *testing.T) {
	calls := map[string]func(auth.AuthStore) error{
		"UserDelete": func(as auth.AuthStore) error {
			_, e := as.UserDelete(&pb.AuthUserDeleteRequest{Name: "u"})
			return e
		},
		"UserChangePassword": func(as auth.AuthStore) error {
			_, e := as.UserChangePassword(&pb.AuthUserChangePasswordRequest{Name: "u", Password: "p"})
			return e
		},
	}
	for cname, call := range calls {
		be := backend.NewDefaultBackend(zap.NewNop(), filepath.Join(t.TempDir(), "db"))
		var tp auth.TokenProvider = wrappedTP{}
		if tp == nil {
			t.Fatal("tp nil")
		}
		as := auth.NewAuthStore(zap.NewNop(), schema.NewAuthBackend(zap.NewNop(), be), tp, 4)
		if _, err := as.UserAdd(&pb.AuthUserAddRequest{Name: "u",
			Options: &authpb.UserAddOptions{NoPassword: true}}); err != nil {
			t.Fatal(err)
		}
		p := panics(func() { _ = call(as) })
		t.Logf("%s with an embedded nil TokenProvider: panic = %v", cname, p)
		if p == nil {
			t.Errorf("%s: no panic", cname)
		}
		be.Close()
	}
}

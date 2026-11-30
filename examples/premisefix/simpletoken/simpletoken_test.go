// Package simpletoken is the Go evidence for the no-mode plan's N3 decision (1) (coordinator-E, 2026-11-28,
// notes/nomode-n3.md, milestone 2): the examples' server configurations set `AuthToken: "simple"` and
// `TokenTTL: 300` whether or not the program enables auth, which is etcd's own default
// (server/embed/config.go at the pin, 18ab647b0: `DefaultAuthToken = "simple"`, line 73, and `NewConfig`'s
// `AuthToken: DefaultAuthToken`, `AuthTokenTTL: 300`, lines 538-540; etcd's `--auth-token`/`--auth-token-ttl`).
// Until then a configuration without auth left both zero: `auth.NewTokenProvider` with the options `""`
// returns the no-op provider (server/auth/store.go:1166), with "simple" the simple one (store.go:1157).
//
// The claim tested: on a store where auth is never enabled (every start in the examples is a fresh boot,
// and a fresh store reports `enabled=false`), the simple provider starts no goroutine and the store's
// behaviour the server reaches is the no-op provider's. Why it holds, by the code: the simple provider's
// constructor only allocates (`newTokenProviderSimple`, simple_token.go:248); its TTL keeper goroutine
// starts in `enable()` (simple_token.go:160), which only `AuthEnable` (store.go:295), `Recover` of an
// enabled store (store.go:415) and `NewAuthStore` of an enabled store (store.go:995) call; every reader of
// the provider is behind `IsAuthEnabled()` (`Authenticate` store.go:338, `AuthInfoFromCtx` store.go:1079,
// `WithRoot` store.go:1182; `CheckPassword`, which the server's `Authenticate` calls before
// `GenTokenPrefix`, v3_server.go:886-898), but `invalidateUser` (UserDelete, UserChangePassword), which on
// the simple provider deletes from its empty token map. The one difference outside the store: NewTokenProvider
// logs a warning ("simple token is not cryptographically signed", store.go:1159) on the server's logger.
package simpletoken

import (
	"context"
	"errors"
	"fmt"
	"runtime"
	"testing"
	"time"

	"go.etcd.io/etcd/api/v3/authpb"
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/server/v3/auth"
	betesting "go.etcd.io/etcd/server/v3/storage/backend/testing"
	"go.etcd.io/etcd/server/v3/storage/schema"
	"go.uber.org/zap"
	"google.golang.org/grpc/metadata"
)

func iw(index uint64) <-chan struct{} {
	ch := make(chan struct{})
	close(ch)
	return ch
}

// settle waits for goroutines that are exiting to be gone, and returns the count.
func settle() int {
	n := runtime.NumGoroutine()
	for i := 0; i < 50; i++ {
		time.Sleep(10 * time.Millisecond)
		m := runtime.NumGoroutine()
		if m == n {
			return m
		}
		n = m
	}
	return n
}

// newStore makes an auth store over a fresh backend with the token options `opts` and the TTL `ttl`
// seconds, as `etcdserver.NewServer` does (server.go:352-369), and the goroutines its making started.
func newStore(t *testing.T, opts string, ttl uint) (auth.AuthStore, int) {
	be, _ := betesting.NewDefaultTmpBackend(t)
	t.Cleanup(func() { betesting.Close(t, be) })
	ab := schema.NewAuthBackend(zap.NewNop(), be)
	before := settle()
	tp, err := auth.NewTokenProvider(zap.NewNop(), opts, iw, time.Duration(ttl)*time.Second)
	if err != nil {
		t.Fatalf("NewTokenProvider(%q): %v", opts, err)
	}
	as := auth.NewAuthStore(zap.NewNop(), ab, tp, 4)
	return as, settle() - before
}

// run applies the admin requests a log may hold while auth is disabled, and the store's reads, and
// describes every result.
func run(as auth.AuthStore) []string {
	var out []string
	add := func(what string, err error) {
		out = append(out, fmt.Sprintf("%s: %v rev=%d enabled=%v", what, err, as.Revision(), as.IsAuthEnabled()))
	}

	md := metadata.NewIncomingContext(context.Background(), metadata.Pairs("token", "u.42"))
	ai, err := as.AuthInfoFromCtx(md)
	add(fmt.Sprintf("AuthInfoFromCtx=%v", ai), err)
	_, err = as.Authenticate(context.Background(), "u", "p")
	add("Authenticate", err)
	_, err = as.CheckPassword("u", "p")
	add("CheckPassword", err)
	ctx := context.Background()
	add(fmt.Sprintf("WithRoot same ctx=%v", as.WithRoot(ctx) == ctx), nil)

	_, err = as.UserAdd(&pb.AuthUserAddRequest{Name: "u", Options: &authpb.UserAddOptions{NoPassword: true}})
	add("UserAdd", err)
	_, err = as.RoleAdd(&pb.AuthRoleAddRequest{Name: "r"})
	add("RoleAdd", err)
	_, err = as.RoleGrantPermission(&pb.AuthRoleGrantPermissionRequest{Name: "r",
		Perm: &authpb.Permission{PermType: authpb.READWRITE, Key: []byte("a"), RangeEnd: []byte("b")}})
	add("RoleGrantPermission", err)
	_, err = as.UserGrantRole(&pb.AuthUserGrantRoleRequest{User: "u", Role: "r"})
	add("UserGrantRole", err)
	ai2 := &auth.AuthInfo{Username: "u", Revision: as.Revision()}
	add("IsPutPermitted", as.IsPutPermitted(ai2, []byte("z")))
	add("IsRangePermitted", as.IsRangePermitted(ai2, []byte("z"), nil))
	_, err = as.UserChangePassword(&pb.AuthUserChangePasswordRequest{Name: "u", HashedPassword: "x"})
	add("UserChangePassword", err)
	_, err = as.RoleRevokePermission(&pb.AuthRoleRevokePermissionRequest{Role: "r", Key: []byte("a"), RangeEnd: []byte("b")})
	add("RoleRevokePermission", err)
	_, err = as.UserDelete(&pb.AuthUserDeleteRequest{Name: "u"})
	add("UserDelete", err)
	_, err = as.RoleDelete(&pb.AuthRoleDeleteRequest{Role: "r"})
	add("RoleDelete", err)
	_, err = as.Authenticate(context.Background(), "u", "p")
	add("Authenticate", err)
	return out
}

// TestSimpleTokenDisabledNoGoroutine: making the store with the simple provider starts no goroutine, as
// with the no-op one, and neither does any request while auth is disabled; closing it stops none either.
func TestSimpleTokenDisabledNoGoroutine(t *testing.T) {
	for _, c := range []struct {
		opts string
		ttl  uint
	}{{"", 0}, {"simple", 300}} {
		as, started := newStore(t, c.opts, c.ttl)
		if started != 0 {
			t.Errorf("%q: making the store started %d goroutines", c.opts, started)
		}
		before := settle()
		run(as)
		if d := settle() - before; d != 0 {
			t.Errorf("%q: the requests left %d goroutines", c.opts, d)
		}
		if err := as.Close(); err != nil {
			t.Errorf("%q: Close: %v", c.opts, err)
		}
	}
}

// TestSimpleTokenDisabledSameBehaviour: every result the requests get is the same with either provider.
func TestSimpleTokenDisabledSameBehaviour(t *testing.T) {
	nop, _ := newStore(t, "", 0)
	simple, _ := newStore(t, "simple", 300)
	a, b := run(nop), run(simple)
	if len(a) != len(b) {
		t.Fatalf("different number of results: %d vs %d", len(a), len(b))
	}
	for i := range a {
		if a[i] != b[i] {
			t.Errorf("result %d differs:\n  \"\":      %s\n  simple: %s", i, a[i], b[i])
		}
	}
	// the store stays disabled, and a read of the provider is refused as such
	if _, err := simple.Authenticate(context.Background(), "u", "p"); !errors.Is(err, auth.ErrAuthNotEnabled) {
		t.Errorf("Authenticate on the disabled store: %v, want ErrAuthNotEnabled", err)
	}
	for _, l := range b {
		t.Log(l)
	}
}

// TestSimpleTokenEnabledControl: the goroutine count does see the simple provider's TTL keeper, which
// starts once auth is enabled (and not with the no-op provider): the measurement above can fail.
func TestSimpleTokenEnabledControl(t *testing.T) {
	for _, c := range []struct {
		opts string
		ttl  uint
		want int
	}{{"", 0, 0}, {"simple", 300, 1}} {
		as, _ := newStore(t, c.opts, c.ttl)
		if _, err := as.UserAdd(&pb.AuthUserAddRequest{Name: "root", Options: &authpb.UserAddOptions{NoPassword: true}}); err != nil {
			t.Fatal(err)
		}
		if _, err := as.RoleAdd(&pb.AuthRoleAddRequest{Name: "root"}); err != nil {
			t.Fatal(err)
		}
		if _, err := as.UserGrantRole(&pb.AuthUserGrantRoleRequest{User: "root", Role: "root"}); err != nil {
			t.Fatal(err)
		}
		before := settle()
		if err := as.AuthEnable(); err != nil {
			t.Fatal(err)
		}
		if d := settle() - before; d != c.want {
			t.Errorf("%q: enabling auth started %d goroutines, want %d", c.opts, d, c.want)
		}
		as.Close()
	}
}

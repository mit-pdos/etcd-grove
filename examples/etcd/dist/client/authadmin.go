package client

import (
	"context"
	"strconv"

	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.uber.org/zap"
	"google.golang.org/grpc"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// The authAdmin workload (Lean: Workload.authAdmin; alone in its deployment, which has the token
// provider): runtime auth administration. Root changes the auth state step by step; after each step
// that takes access away, a principal the step concerns must be refused, and after each step that
// leaves it permitted, it must not be refused for lack of permission. It checks one property:
// a request sent after an administration request returned is checked against an auth state that
// includes it. Writes are checked at apply, in log order (apply/auth.go's authApplierV3.Put,
// store.go's isOpPermitted, which reads the applying member's current users and roles); linearizable
// reads are checked after the member has applied up to the read index (v3_server.go's Range:
// LinearizableReadNotify, then doSerialize's chk).
//
// Keys are under aaPrefix (the range [aaPrefix, aaEnd)): user aaUser's role aaRole is granted
// READWRITE on it. The steps, each request through root's client of eps[0]; w's client is of
// eps[1 mod k], w2's of eps[2 mod k], anon's of eps[1 mod k]:
//
//  1. set-up, auth off (anonymous client): user root with role root; AuthEnable;
//  2. RoleAdd rw, RoleGrantPermission rw [au/, au0), UserAdd w, UserGrantRole w rw; w uses the range;
//     RoleRevokePermission rw [au/, au0): w refused;
//  3. RoleGrantPermission rw again; w uses the range; UserRevokeRole w rw: w refused;
//  4. UserGrantRole w rw; w uses the range; RoleDelete rw: w refused;
//  5. RoleAdd rw, RoleGrantPermission, UserGrantRole w rw; w uses the range; UserChangePassword w: a
//     new client of w with the old password, at eps[1 mod k], fails to connect (aaPwRefused; the
//     member reads linearizably before it checks a password, v3_server.go's Authenticate, and the two
//     passwords share no bcrypt hash: Lean's bcrypt.noCollision_aaPw). w's old token is not checked: a
//     member that installs the change by snapshot keeps it valid,
//     nonissues/etcd-auth-snapshot-keeps-invalidated-token.md;
//  6. w2, a new client of w with the new password, uses the range; UserDelete w: w2 refused;
//  7. AuthDisable; anon, a client with no credentials, uses the range; AuthEnable: anon refused.
//
// "Refused" (aaRevoked) is a panic if a Put of a fresh key in the range, or a linearizable Get of the
// range, returns no error. "Uses the range" (aaUse) sends the same two requests, right after the
// request that left the principal permitted, and is a panic if one is refused for lack of permission
// (aaPermitted); any other error is allowed (a timeout, a token the member does not know, a member
// that is behind), and the successes are counted for the note. Every administration request's error
// ends the workload (an unknown outcome: the step may or may not take effect, now or later), as does
// every client that fails to connect. No watch is checked (a watch's permission is checked once, at
// its creation, against the serving member's state, with no read index: v3rpc/watch.go's
// isWatchPermitted), nor any serializable read (served from the member's state as it is), nor a
// write's absence from the history (an error is an unknown outcome: a refused-looking Put sent before
// a later grant may be applied after it).
const (
	aaPrefix = "au/"
	aaEnd    = "au0" // the end of the prefix au/ ('/' + 1)
	aaUser   = "w"
	aaRole   = "rw"
	aaPw1    = "w-pw1"
	aaPw2    = "w-pw2"
)

// aaErr runs one request through f with the request timeout and returns its error.
func aaErr(f func(ctx context.Context) error) error {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	err := f(ctx)
	cancel()
	return err
}

// aaReq runs one request through f with the request timeout, and reports whether it returned with no
// error.
func aaReq(f func(ctx context.Context) error) bool {
	return aaErr(f) == nil
}

// aaGrant makes role rw with READWRITE on [aaPrefix, aaEnd) (newRole: RoleAdd first) and grants it to
// w, through root; it reports whether every request returned.
func aaGrant(root *clientv3.Client, newRole bool) bool {
	if newRole && !aaReq(func(ctx context.Context) error { _, err := root.Auth.RoleAdd(ctx, aaRole); return err }) {
		return false
	}
	return aaReq(func(ctx context.Context) error {
		_, err := root.Auth.RoleGrantPermission(ctx, aaRole, aaPrefix, aaEnd, clientv3.PermissionType(clientv3.PermReadWrite))
		return err
	})
}

// aaGrantUser grants role rw to w through root.
func aaGrantUser(root *clientv3.Client) bool {
	return aaReq(func(ctx context.Context) error { _, err := root.Auth.UserGrantRole(ctx, aaUser, aaRole); return err })
}

// aaPermitted panics if err says that who's request req was refused for lack of permission:
// ErrPermissionDenied, or, for a client with no credentials (anon), ErrUserEmpty, the only refusal
// such a client gets (store.go's isOpPermitted). A user's request that fails with ErrUserEmpty, or for
// its token, was not denied: its token was lost, or its member is behind.
func aaPermitted(err error, who string, anon bool, req string) {
	if err == rpctypes.ErrPermissionDenied || (anon && err == rpctypes.ErrUserEmpty) {
		panic("dist authAdmin: " + who + "'s permitted " + req + " was refused")
	}
}

// aaUse is a Put of aaPrefix+key and a linearizable Get of the range through cli, right after an
// administration request that left who permitted (anon: who has no credentials, and auth is off); it
// panics if either is refused for lack of permission, and reports how many returned with no error.
func aaUse(cli *clientv3.Client, who string, anon bool, key string) int {
	n := 0
	err := aaErr(func(ctx context.Context) error { _, err := cli.Put(ctx, aaPrefix+key, "v"); return err })
	aaPermitted(err, who, anon, "Put")
	if err == nil {
		n++
	}
	err = aaErr(func(ctx context.Context) error {
		_, err := cli.Get(ctx, aaPrefix, clientv3.WithRange(aaEnd))
		return err
	})
	aaPermitted(err, who, anon, "Get")
	if err == nil {
		n++
	}
	return n
}

// aaRevoked panics unless a Put of aaPrefix+key and a linearizable Get of the range, through cli,
// both fail: after step's administration request returned, who may neither write nor read the range.
func aaRevoked(cli *clientv3.Client, who string, step string, key string) {
	if aaReq(func(ctx context.Context) error { _, err := cli.Put(ctx, aaPrefix+key, "v"); return err }) {
		panic("dist authAdmin: " + who + "'s Put after " + step + " was not refused")
	}
	if aaReq(func(ctx context.Context) error {
		_, err := cli.Get(ctx, aaPrefix, clientv3.WithRange(aaEnd))
		return err
	}) {
		panic("dist authAdmin: " + who + "'s Get after " + step + " was not refused")
	}
}

// aaPwRefused panics if a new client of name with password pw connects to addr: after step's
// administration request returned, pw is not name's password. Auth must be on (clientv3.New succeeds
// with any password while it is off).
func aaPwRefused(addr string, name string, pw string, step string) {
	_, err := newUserClient(addr, name, pw)
	if err == nil {
		panic("dist authAdmin: " + name + "'s old password after " + step + " was not refused")
	}
}

// aaOnceClient is a client of addr for the administration requests (the set-up's anonymous one, name
// ""; root's otherwise) that makes one attempt per call (MaxUnaryRetries: 1, as k8s/etcd3's client):
// an administration request is sent at most once, so one that returned an error is never applied
// later, after a request the workload sent afterwards (a stale grant re-applied after a revocation).
// The proof's admin updates then fire at most once (#101 7906350240, option 2; that a retried attempt
// was refused, never applied, is true of etcd but not yet stated by the proof: a follow-up). The
// principals' clients (w, w2, anon) keep the default retrying client.
func aaOnceClient(addr string, name string, pw string) (*clientv3.Client, error) {
	return clientv3.New(clientv3.Config{
		Endpoints:            []string{addr},
		DialTimeout:          etcdstart.DialTimeout,
		DialKeepAliveTime:    etcdstart.KeepAliveTime,
		DialKeepAliveTimeout: etcdstart.KeepAliveTimeout,
		Username:             name,
		Password:             pw,
		Logger:               zap.NewNop(),
		DialOptions:          []grpc.DialOption{grpc.WithNoProxy()},
		MaxUnaryRetries:      1,
	})
}

// RunAuthAdmin is the authAdmin workload (above), against the members' client endpoints eps.
func RunAuthAdmin(eps []string, ready func()) Result {
	k := len(eps)
	a0, a1, a2 := eps[0], eps[1%k], eps[2%k]
	cli, err := aaOnceClient(a0, "", "")
	if err != nil {
		return ended("authAdmin: a client failed to connect")
	}
	if !aaReq(func(ctx context.Context) error { _, err := cli.Auth.UserAdd(ctx, "root", rootPw); return err }) ||
		!aaReq(func(ctx context.Context) error { _, err := cli.Auth.UserGrantRole(ctx, "root", "root"); return err }) ||
		!aaReq(func(ctx context.Context) error { _, err := cli.Auth.AuthEnable(ctx); return err }) {
		return ended("authAdmin: the set-up failed")
	}
	root, err := aaOnceClient(a0, "root", rootPw)
	if err != nil {
		return ended("authAdmin: root's client failed to connect")
	}
	ready()
	used := 0

	// 2. a permission revoked from the role
	if !aaGrant(root, true) ||
		!aaReq(func(ctx context.Context) error { _, err := root.Auth.UserAdd(ctx, aaUser, aaPw1); return err }) ||
		!aaGrantUser(root) {
		return ended("authAdmin: step 2's grants failed")
	}
	w, err := newUserClient(a1, aaUser, aaPw1)
	if err != nil {
		return ended("authAdmin: w's client failed to connect")
	}
	used += aaUse(w, "w", false, "w/u2")
	if !aaReq(func(ctx context.Context) error {
		_, err := root.Auth.RoleRevokePermission(ctx, aaRole, aaPrefix, aaEnd)
		return err
	}) {
		return ended("authAdmin: RoleRevokePermission failed")
	}
	aaRevoked(w, "w", "RoleRevokePermission", "w/r2")

	// 3. the role revoked from the user
	if !aaGrant(root, false) {
		return ended("authAdmin: step 3's grant failed")
	}
	used += aaUse(w, "w", false, "w/u3")
	if !aaReq(func(ctx context.Context) error { _, err := root.Auth.UserRevokeRole(ctx, aaUser, aaRole); return err }) {
		return ended("authAdmin: UserRevokeRole failed")
	}
	aaRevoked(w, "w", "UserRevokeRole", "w/r3")

	// 4. the role deleted
	if !aaGrantUser(root) {
		return ended("authAdmin: step 4's grant failed")
	}
	used += aaUse(w, "w", false, "w/u4")
	if !aaReq(func(ctx context.Context) error { _, err := root.Auth.RoleDelete(ctx, aaRole); return err }) {
		return ended("authAdmin: RoleDelete failed")
	}
	aaRevoked(w, "w", "RoleDelete", "w/r4")

	// 5. the password changed
	if !aaGrant(root, true) || !aaGrantUser(root) {
		return ended("authAdmin: step 5's grants failed")
	}
	used += aaUse(w, "w", false, "w/u5")
	if !aaReq(func(ctx context.Context) error {
		_, err := root.Auth.UserChangePassword(ctx, aaUser, aaPw2)
		return err
	}) {
		return ended("authAdmin: UserChangePassword failed")
	}
	aaPwRefused(a1, aaUser, aaPw1, "UserChangePassword")

	// 6. the user deleted
	w2, err := newUserClient(a2, aaUser, aaPw2)
	if err != nil {
		return ended("authAdmin: w2's client failed to connect")
	}
	used += aaUse(w2, "w2", false, "w/u6")
	if !aaReq(func(ctx context.Context) error { _, err := root.Auth.UserDelete(ctx, aaUser); return err }) {
		return ended("authAdmin: UserDelete failed")
	}
	aaRevoked(w2, "w2", "UserDelete", "w/r6")

	// 7. auth toggled off and on: a client with no credentials
	if !aaReq(func(ctx context.Context) error { _, err := root.Auth.AuthDisable(ctx); return err }) {
		return ended("authAdmin: AuthDisable failed")
	}
	anon, err := newClient([]string{a1})
	if err != nil {
		return ended("authAdmin: anon's client failed to connect")
	}
	used += aaUse(anon, "anon", true, "anon/u7")
	if !aaReq(func(ctx context.Context) error { _, err := root.Auth.AuthEnable(ctx); return err }) {
		return ended("authAdmin: AuthEnable failed")
	}
	aaRevoked(anon, "anon", "AuthEnable", "anon/r7")
	return Result{Checked: true, Note: "permitted requests returned: " + strconv.Itoa(used) + " of 12"}
}

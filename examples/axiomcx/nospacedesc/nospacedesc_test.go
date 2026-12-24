// Package nospacedesc holds the Go evidence for adding "etcdserver: mvcc: database space exceeded"
// (rpctypes.ErrGRPCNoSpace's description) to handlerDescs (notes/axiom-review/nospace-desc.md, #102): an
// attempt's error with that description is a handler's own. Tests only, no Goose project.
//
// TestUnaryRPCs: which unary RPCs of a real member answer it. One embedded member of a small quota, a clientv3
// client over TCP, every unary method of KV, Lease, Cluster, Auth and Maintenance (checked against the service
// descriptors) with no alarm, then with the NOSPACE alarm on and the database over its quota (the gRPC layer's
// check refuses), then with the alarm on and the database emptied (the capped applier refuses). Exactly Put, Txn
// with a put in it and LeaseGrant answer it.
//
// TestSources: the string is nowhere in the grpc module, and once in etcd's modules, at ErrGRPCNoSpace.
//
// Run (from examples/), TMPDIR on a disk with room for a WAL (64 MB):
//
//	GOTOOLCHAIN=go1.27.3 TMPDIR=<dir> go test -race -v ./axiomcx/nospacedesc/
package nospacedesc

import (
	"bytes"
	"context"
	"errors"
	"io/fs"
	"net/url"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/embed"
	"google.golang.org/grpc"
	"google.golang.org/grpc/status"
)

const (
	noSpaceDesc = "etcdserver: mvcc: database space exceeded"
	quota       = 2 << 20
)

// recorder notes, below the client's retry interceptor, the method of every attempt and the methods answered
// with noSpaceDesc.
type recorder struct {
	mu      sync.Mutex
	called  map[string]bool
	noSpace map[string]bool
}

func (r *recorder) reset() {
	r.mu.Lock()
	defer r.mu.Unlock()
	r.called, r.noSpace = map[string]bool{}, map[string]bool{}
}

func (r *recorder) intercept(ctx context.Context, method string, req, reply any, cc *grpc.ClientConn,
	invoker grpc.UnaryInvoker, opts ...grpc.CallOption) error {
	err := invoker(ctx, method, req, reply, cc, opts...)
	r.mu.Lock()
	defer r.mu.Unlock()
	r.called[method] = true
	if err != nil && status.Convert(err).Message() == noSpaceDesc {
		r.noSpace[method] = true
	}
	return err
}

func start(t *testing.T) string {
	zero := []url.URL{{Scheme: "http", Host: "127.0.0.1:0"}} // the kernel picks the ports
	cfg := embed.NewConfig()
	cfg.Dir = filepath.Join(t.TempDir(), "m0")
	cfg.ListenClientUrls, cfg.AdvertiseClientUrls = zero, zero
	cfg.ListenPeerUrls, cfg.AdvertisePeerUrls = zero, zero
	cfg.InitialCluster = cfg.InitialClusterFromName(cfg.Name)
	cfg.QuotaBackendBytes = quota
	cfg.UnsafeNoFsync = true
	cfg.BcryptCost = 4
	cfg.LogLevel = "panic"
	e, err := embed.StartEtcd(cfg)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(e.Close)
	select {
	case <-e.Server.ReadyNotify():
	case <-time.After(20 * time.Second):
		t.Fatal("the member is not ready")
	}
	return e.Clients[0].Addr().String()
}

func newClient(t *testing.T, ep, user, password string, r *recorder) *clientv3.Client {
	cli, err := clientv3.New(clientv3.Config{
		Endpoints: []string{ep}, Username: user, Password: password, DialTimeout: 5 * time.Second,
		DialOptions: []grpc.DialOption{grpc.WithChainUnaryInterceptor(r.intercept)},
	})
	if err != nil {
		t.Fatal(err)
	}
	return cli
}

// The verdicts of a call.
const (
	ok      = iota // succeeds, alarm or not
	refused        // a write that takes space: noSpaceDesc while the alarm is on, else succeeds
	other          // any answer but noSpaceDesc
)

type sweeper struct {
	t     *testing.T
	ctx   context.Context
	phase string
	on    bool // the alarm is on
	n     int  // the sweep's number: its lease, key and member are its own
}

func (s *sweeper) check(name string, want int, err error) {
	s.t.Helper()
	noSpace := err != nil && status.Convert(err).Message() == noSpaceDesc
	if is := errors.Is(err, rpctypes.ErrNoSpace); is != noSpace {
		s.t.Errorf("%s: %s: errors.Is(ErrNoSpace) = %v, description %q", s.phase, name, is, status.Convert(err).Message())
	}
	s.t.Logf("%s: %-34s %v", s.phase, name, err)
	switch {
	case want == refused && s.on:
		if !noSpace {
			s.t.Errorf("%s: %s: %v, want %q", s.phase, name, err, noSpaceDesc)
		}
	case noSpace:
		s.t.Errorf("%s: %s: answered %q", s.phase, name, noSpaceDesc)
	case want != other && err != nil:
		s.t.Errorf("%s: %s: %v, want success", s.phase, name, err)
	}
}

func e(_ any, err error) error { return err }

// sweep calls every unary method. The lease `id`, a key attached, and the key "small/n" exist; the alarm is off after it (it ends with the disarm).
func (s *sweeper) sweep(cli *clientv3.Client, ep string, r *recorder, id clientv3.LeaseID) {
	ctx, tag := s.ctx, strings.ReplaceAll(s.phase, " ", "-")
	put := clientv3.OpPut("k", "v")
	never := clientv3.Compare(clientv3.Version("absent"), ">", 0)
	big := strings.Repeat("v", 1024)

	// KV
	s.check("Put", refused, e(cli.Put(ctx, "k", "v")))
	s.check("Put, 1 KiB", refused, e(cli.Put(ctx, "k", big)))
	s.check("Txn, a put", refused, e(cli.Txn(ctx).Then(put).Commit()))
	s.check("Txn, a put not taken", refused, e(cli.Txn(ctx).If(never).Then(put).Commit()))
	s.check("Txn, a nested put", refused, e(cli.Txn(ctx).Then(clientv3.OpTxn(nil, []clientv3.Op{put}, nil)).Commit()))
	s.check("Txn, read-only", ok, e(cli.Txn(ctx).Then(clientv3.OpGet("k")).Commit()))
	s.check("Txn, a delete", ok, e(cli.Txn(ctx).Then(clientv3.OpDelete("absent")).Commit()))
	s.check("Txn, empty", ok, e(cli.Txn(ctx).Commit()))
	s.check("Get", ok, e(cli.Get(ctx, "k")))
	s.check("Get, serializable", ok, e(cli.Get(ctx, "k", clientv3.WithSerializable())))
	s.check("Get, future revision", other, e(cli.Get(ctx, "k", clientv3.WithRev(1<<40))))
	del, err := cli.Delete(ctx, "small/"+strconv.Itoa(s.n))
	s.check("DeleteRange", ok, err)
	if err == nil {
		s.check("Compact", ok, e(cli.Compact(ctx, del.Header.Revision)))
	}
	s.check("Compact, future revision", other, e(cli.Compact(ctx, 1<<40)))

	// Lease
	g, err := cli.Grant(ctx, 600)
	s.check("LeaseGrant", refused, err)
	if err == nil {
		s.check("LeaseRevoke of it", ok, e(cli.Revoke(ctx, g.ID)))
	}
	s.check("LeaseTimeToLive", ok, e(cli.TimeToLive(ctx, id, clientv3.WithAttachedKeys())))
	s.check("LeaseLeases", ok, e(cli.Leases(ctx)))
	s.check("LeaseRevoke, a key attached", ok, e(cli.Revoke(ctx, id)))
	s.check("LeaseRevoke, no such lease", other, e(cli.Revoke(ctx, 12345)))

	// Cluster
	ms, err := cli.MemberList(ctx)
	s.check("MemberList", ok, err)
	if err != nil {
		return
	}
	self := ms.Members[0].ID
	// a member's id is a hash of its URLs and the second, and a removed id is refused: a URL for each sweep
	peer := "http://127.0.0.1:" + strconv.Itoa(2*s.n+1)
	added, err := cli.MemberAddAsLearner(ctx, []string{peer})
	s.check("MemberAdd, a learner", ok, err)
	if err == nil {
		m := added.Member.ID
		s.check("MemberUpdate", ok, e(cli.MemberUpdate(ctx, m, []string{"http://127.0.0.1:" + strconv.Itoa(2*s.n+2)})))
		s.check("MemberPromote, not ready", other, e(cli.MemberPromote(ctx, m)))
		s.check("MemberRemove", ok, e(cli.MemberRemove(ctx, m)))
	}

	// Maintenance
	s.check("Status", ok, e(cli.Status(ctx, ep)))
	s.check("HashKV", ok, e(cli.HashKV(ctx, ep, 0)))
	s.check("Hash", ok, e(pb.NewMaintenanceClient(cli.ActiveConnection()).Hash(ctx, &pb.HashRequest{})))
	s.check("MoveLeader, no such member", other, e(cli.MoveLeader(ctx, self+1)))
	s.check("Downgrade, validate", other, e(cli.Downgrade(ctx, clientv3.DowngradeAction(pb.DowngradeRequest_VALIDATE), "3.0")))

	// Auth, off
	role, user := "role-"+tag, "user-"+tag
	s.check("RoleAdd", ok, e(cli.RoleAdd(ctx, role)))
	s.check("RoleGrantPermission", ok,
		e(cli.RoleGrantPermission(ctx, role, "a", "b", clientv3.PermissionType(clientv3.PermReadWrite))))
	s.check("RoleGet", ok, e(cli.RoleGet(ctx, role)))
	s.check("RoleList", ok, e(cli.RoleList(ctx)))
	s.check("RoleRevokePermission", ok, e(cli.RoleRevokePermission(ctx, role, "a", "b")))
	s.check("UserAdd", ok, e(cli.UserAdd(ctx, user, "p")))
	s.check("UserChangePassword", ok, e(cli.UserChangePassword(ctx, user, "q")))
	s.check("UserGrantRole", ok, e(cli.UserGrantRole(ctx, user, role)))
	s.check("UserGet", ok, e(cli.UserGet(ctx, user)))
	s.check("UserList", ok, e(cli.UserList(ctx)))
	s.check("UserRevokeRole", ok, e(cli.UserRevokeRole(ctx, user, role)))
	s.check("UserDelete", ok, e(cli.UserDelete(ctx, user)))
	s.check("RoleDelete", ok, e(cli.RoleDelete(ctx, role)))
	s.check("AuthStatus", ok, e(cli.AuthStatus(ctx)))
	s.check("Authenticate, auth off", other, e(cli.Authenticate(ctx, "root", "p")))

	// Auth, on
	s.check("UserAdd root", ok, e(cli.UserAdd(ctx, "root", "p")))
	s.check("RoleAdd root", ok, e(cli.RoleAdd(ctx, "root")))
	s.check("UserGrantRole root", ok, e(cli.UserGrantRole(ctx, "root", "root")))
	s.check("AuthEnable", ok, e(cli.AuthEnable(ctx)))
	root := newClient(s.t, ep, "root", "p", r) // Authenticate, by the client's token refresh
	defer root.Close()
	s.check("Authenticate, auth on", ok, e(root.Authenticate(ctx, "root", "p")))
	s.check("Authenticate, wrong password", other, e(root.Authenticate(ctx, "root", "x")))
	s.check("Put, auth on", refused, e(root.Put(ctx, "k", "v")))
	s.check("Get, auth on", ok, e(root.Get(ctx, "k")))
	s.check("Get, no credentials", other, e(cli.Get(ctx, "k")))
	s.check("AuthDisable", ok, e(root.AuthDisable(ctx)))
	s.check("UserDelete root", ok, e(cli.UserDelete(ctx, "root")))
	s.check("RoleDelete root", ok, e(cli.RoleDelete(ctx, "root")))

	// the alarm, last. Defragment also: it shrinks the database.
	list, err := cli.AlarmList(ctx)
	s.check("AlarmList", ok, err)
	if err != nil {
		return
	}
	if (len(list.Alarms) > 0) != s.on {
		s.t.Errorf("%s: alarms %v, want on = %v", s.phase, list.Alarms, s.on)
	}
	s.check("Alarm, disarm", ok, e(cli.AlarmDisarm(ctx, &clientv3.AlarmMember{MemberID: self, Alarm: pb.AlarmType_NOSPACE})))
	s.check("Defragment", ok, e(cli.Defragment(ctx, ep)))
}

// checkMethods: every unary method was called, and exactly the methods `want` answered noSpaceDesc.
func checkMethods(t *testing.T, phase string, r *recorder, want ...string) {
	r.mu.Lock()
	defer r.mu.Unlock()
	expect := map[string]bool{}
	for _, m := range want {
		expect["/etcdserverpb."+m] = true
	}
	n := 0
	for _, d := range []grpc.ServiceDesc{pb.KV_ServiceDesc, pb.Lease_ServiceDesc, pb.Cluster_ServiceDesc,
		pb.Auth_ServiceDesc, pb.Maintenance_ServiceDesc} {
		for _, m := range d.Methods {
			n++
			name := "/" + d.ServiceName + "/" + m.MethodName
			if !r.called[name] {
				t.Errorf("%s: %s was not called", phase, name)
			}
			if r.noSpace[name] != expect[name] {
				t.Errorf("%s: %s answered noSpaceDesc: %v, want %v", phase, name, r.noSpace[name], expect[name])
			}
		}
	}
	t.Logf("%s: %d unary methods, answered noSpaceDesc: %v", phase, n, r.noSpace)
}

func TestUnaryRPCs(t *testing.T) {
	r := &recorder{}
	r.reset()
	ep := start(t)
	cli := newClient(t, ep, "", "", r)
	defer cli.Close()
	ctx, cancel := context.WithTimeout(context.Background(), 45*time.Second)
	defer cancel()
	must := func(err error) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
	}
	// each sweep revokes a lease with a key and deletes a key; all are made before the alarm
	var ids []clientv3.LeaseID
	for i := 0; i < 3; i++ {
		g, err := cli.Grant(ctx, 600)
		must(err)
		must(e(cli.Put(ctx, "leased/"+strconv.Itoa(i), "v", clientv3.WithLease(g.ID))))
		must(e(cli.Put(ctx, "small/"+strconv.Itoa(i), "v")))
		ids = append(ids, g.ID)
	}
	dbSize := func() int64 {
		st, err := cli.Status(ctx, ep)
		must(err)
		return st.DbSize
	}
	fill := func() { // until a put is refused, which raises the alarm
		for i := 0; i < 500; i++ {
			err := e(cli.Put(ctx, "fill/"+strconv.Itoa(i), strings.Repeat("v", 32<<10)))
			if errors.Is(err, rpctypes.ErrNoSpace) {
				return
			}
			must(err)
		}
		t.Fatal("the quota was not reached")
	}

	writes := []string{"KV/Put", "KV/Txn", "Lease/LeaseGrant"}

	r.reset()
	(&sweeper{t, ctx, "no alarm", false, 0}).sweep(cli, ep, r, ids[0])
	checkMethods(t, "no alarm", r)

	fill()
	t.Logf("over quota: db %d, quota %d", dbSize(), quota)
	r.reset()
	(&sweeper{t, ctx, "over quota", true, 1}).sweep(cli, ep, r, ids[1])
	checkMethods(t, "over quota", r, writes...)

	fill() // the alarm again, then the space freed
	del, err := cli.Delete(ctx, "fill/", clientv3.WithPrefix())
	must(err)
	must(e(cli.Compact(ctx, del.Header.Revision, clientv3.WithCompactPhysical())))
	must(e(cli.Defragment(ctx, ep)))
	if n := dbSize(); n >= quota/2 {
		t.Fatalf("db %d after the defragmentation, quota %d", n, quota)
	}
	r.reset()
	(&sweeper{t, ctx, "emptied", true, 2}).sweep(cli, ep, r, ids[2])
	checkMethods(t, "emptied", r, writes...)

	must(e(cli.Put(ctx, "k", "v"))) // disarmed by the sweep
}

// moduleDir is the directory of a module of this build (with its replacement, the pinned one).
func moduleDir(t *testing.T, module string) string {
	out, err := exec.Command("go", "list", "-m", "-f", "{{.Dir}} {{.Version}}", module).Output()
	if err != nil {
		t.Fatalf("go list -m %s: %v", module, err)
	}
	dir, version, _ := strings.Cut(strings.TrimSpace(string(out)), " ")
	if dir == "" {
		t.Fatalf("%s: no directory", module)
	}
	t.Logf("%s %s: %s", module, version, dir)
	return dir
}

// occurrences lists the files below dir containing text, and counts the files read.
func occurrences(t *testing.T, dir, text string) (found []string, n int) {
	err := filepath.WalkDir(dir, func(p string, d fs.DirEntry, err error) error {
		if err != nil || !d.Type().IsRegular() {
			return err
		}
		b, err := os.ReadFile(p)
		if err != nil {
			return err
		}
		n++
		for i := 0; i < bytes.Count(b, []byte(text)); i++ {
			rel, _ := filepath.Rel(dir, p)
			found = append(found, rel)
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	return found, n
}

func TestSources(t *testing.T) {
	found, n := occurrences(t, moduleDir(t, "google.golang.org/grpc"), "database space exceeded")
	if len(found) != 0 || n < 500 {
		t.Errorf("grpc: %d files read, found in %v", n, found)
	}
	for module, want := range map[string]string{
		"go.etcd.io/etcd/api/v3":        "v3rpc/rpctypes/error.go",
		"go.etcd.io/etcd/server/v3":     "",
		"go.etcd.io/etcd/client/v3":     "",
		"go.etcd.io/etcd/client/pkg/v3": "",
		"go.etcd.io/etcd/pkg/v3":        "",
	} {
		found, n := occurrences(t, moduleDir(t, module), noSpaceDesc)
		if strings.Join(found, " ") != want || n == 0 {
			t.Errorf("%s: %d files read, found in %v, want %q", module, n, found, want)
		}
	}
}

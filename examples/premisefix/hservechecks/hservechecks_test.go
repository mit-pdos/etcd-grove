//go:build hservechecks

// Package hservechecks tests, against a real etcd cluster at etc/goose.py's etcd pin, the facts the
// hServe obligations (robust plan v5, "Serve and peers") rest on, at an auth-off member:
//
//  1. TestFailedWriteTxn: a writing Txn that fails at apply (IgnoreValue on a missing key, an unknown
//     lease, a Range at a compacted or a future revision) answers the apply error's gRPC error, whose
//     description is none of the client's refusals (cache/v3 Base.lean `refusalDescs`, the
//     descriptions after which clientv3's retry interceptor resends a write), and writes nothing.
//  2. TestCompactedBoundaries: Range at the compaction revision succeeds, below it fails as compacted;
//     Compact at or below the compaction revision fails as compacted, above the current one as future.
//  3. TestQuotaStrictThreshold: the quota refuses a request whose cost brings the backend's size
//     exactly to the quota (BackendQuota.Available: size+cost < quota, strict), accepts one byte less,
//     and charges a Txn the larger of its two branches (not the branch it executes).
//
// Not compiled in the examples module (the integration framework's dependencies): run it as a package
// of etcd's tests module, in a checkout of the fork at the etcd pin:
//
//	mkdir $ETCD/tests/integration/hservechecks
//	cp hservechecks_test.go $ETCD/tests/integration/hservechecks/
//	cd $ETCD/tests && go test -tags hservechecks ./integration/hservechecks -count=1 -v
package hservechecks

import (
	"context"
	"errors"
	"slices"
	"strings"
	"testing"
	"time"

	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/tests/v3/framework/integration"
	"google.golang.org/grpc/status"
)

// The client's refusal descriptions (Proof/go_etcd_io/etcd/cache/v3/Base.lean, refusalDescs).
var refusalDescs = []string{
	"etcdserver: invalid auth token", "etcdserver: revision of auth store is old",
	"etcdserver: user name is empty", "etcdserver: rpc not supported for learner",
	"there is no address available", "there is no connection available",
}

func desc(err error) string {
	if s, ok := status.FromError(err); ok {
		return s.Message()
	}
	var ee rpctypes.EtcdError
	if errors.As(err, &ee) {
		return ee.Error()
	}
	return err.Error()
}

func rev(t *testing.T, c *clientv3.Client) int64 {
	t.Helper()
	r, err := c.Get(context.Background(), "\x00")
	if err != nil {
		t.Fatal(err)
	}
	return r.Header.Revision
}

func TestFailedWriteTxn(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 3})
	defer clus.Terminate(t)
	clus.WaitLeader(t)
	ctx := context.Background()
	lead := clus.WaitLeader(t)

	c0 := clus.Client(0)
	for i := 0; i < 5; i++ {
		if _, err := c0.Put(ctx, "k", "v"); err != nil {
			t.Fatal(err)
		}
	}
	cr := rev(t, c0)
	if _, err := c0.Compact(ctx, cr-2, clientv3.WithCompactPhysical()); err != nil {
		t.Fatal(err)
	}

	cases := []struct {
		name string
		ops  []clientv3.Op
		want error
	}{
		{"ignoreValueMissing", []clientv3.Op{clientv3.OpPut("missing", "", clientv3.WithIgnoreValue())}, rpctypes.ErrKeyNotFound},
		{"unknownLease", []clientv3.Op{clientv3.OpPut("w1", "v", clientv3.WithLease(clientv3.LeaseID(0x7777)))}, rpctypes.ErrLeaseNotFound},
		{"rangeCompacted", []clientv3.Op{clientv3.OpPut("w2", "v"), clientv3.OpGet("k", clientv3.WithRev(cr-4))}, rpctypes.ErrCompacted},
		{"rangeFuture", []clientv3.Op{clientv3.OpPut("w3", "v"), clientv3.OpGet("k", clientv3.WithRev(cr+1000))}, rpctypes.ErrFutureRev},
	}
	for i := range clus.Members {
		c := clus.Client(i)
		role := "follower"
		if i == lead {
			role = "leader"
		}
		for _, tc := range cases {
			before := rev(t, c)
			resp, err := c.Txn(ctx).Then(tc.ops...).Commit()
			d := ""
			if err != nil {
				d = desc(err)
			}
			t.Logf("%s/%s: resp=%v err=%v desc=%q", role, tc.name, resp != nil, err, d)
			if err == nil || !errors.Is(err, tc.want) {
				t.Errorf("%s/%s: want %v, got %v", role, tc.name, tc.want, err)
			}
			if resp != nil {
				t.Errorf("%s/%s: a response with the error", role, tc.name)
			}
			if slices.Contains(refusalDescs, d) {
				t.Errorf("%s/%s: refusal description %q", role, tc.name, d)
			}
			if after := rev(t, c); after != before {
				t.Errorf("%s/%s: revision moved %d -> %d", role, tc.name, before, after)
			}
			for _, op := range tc.ops {
				if op.IsPut() {
					g, err := c.Get(ctx, string(op.KeyBytes()))
					if err != nil {
						t.Fatal(err)
					}
					if len(g.Kvs) != 0 {
						t.Errorf("%s/%s: the failed Txn wrote %q", role, tc.name, op.KeyBytes())
					}
				}
			}
		}
	}
}

func TestCompactedBoundaries(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 1})
	defer clus.Terminate(t)
	ctx := context.Background()
	c := clus.Client(0)
	for i := 0; i < 6; i++ {
		if _, err := c.Put(ctx, "k", "v"); err != nil {
			t.Fatal(err)
		}
	}
	cur := rev(t, c)
	crev := cur - 3
	if _, err := c.Compact(ctx, crev); err != nil {
		t.Fatal(err)
	}
	check := func(name string, err error, want error) {
		d := ""
		if err != nil {
			d = desc(err)
		}
		t.Logf("%s: err=%v desc=%q", name, err, d)
		if want == nil && err != nil || want != nil && !errors.Is(err, want) {
			t.Errorf("%s: want %v, got %v", name, want, err)
		}
		if slices.Contains(refusalDescs, d) {
			t.Errorf("%s: refusal description %q", name, d)
		}
	}
	_, err := c.Get(ctx, "k", clientv3.WithRev(crev))
	check("rangeAtCompactRev", err, nil)
	_, err = c.Get(ctx, "k", clientv3.WithRev(crev-1))
	check("rangeBelowCompactRev", err, rpctypes.ErrCompacted)
	_, err = c.Get(ctx, "k", clientv3.WithRev(cur+1))
	check("rangeFuture", err, rpctypes.ErrFutureRev)
	_, err = c.Compact(ctx, crev)
	check("compactAtCompactRev", err, rpctypes.ErrCompacted)
	_, err = c.Compact(ctx, crev-1)
	check("compactBelow", err, rpctypes.ErrCompacted)
	_, err = c.Compact(ctx, cur+1)
	check("compactFuture", err, rpctypes.ErrFutureRev)
	_, err = c.Compact(ctx, cur)
	check("compactAtCurrent", err, nil)
}

const quota = 1 << 20

// The backend's size as Status reports it (backend.Size()), once two reads 500ms apart agree (the
// batch transaction commits every 100ms).
func stableSize(t *testing.T, c *clientv3.Client, ep string) int64 {
	t.Helper()
	var last int64 = -1
	for i := 0; i < 50; i++ {
		s, err := c.Status(context.Background(), ep)
		if err != nil {
			t.Fatal(err)
		}
		if s.DbSize == last {
			return last
		}
		last = s.DbSize
		time.Sleep(500 * time.Millisecond)
	}
	t.Fatal("backend size not stable")
	return 0
}

func disarm(t *testing.T, c *clientv3.Client) {
	t.Helper()
	a, err := c.AlarmList(context.Background())
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range a.Alarms {
		if _, err := c.AlarmDisarm(context.Background(), (*clientv3.AlarmMember)(m)); err != nil {
			t.Fatal(err)
		}
	}
}

func TestQuotaStrictThreshold(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 1, QuotaBackendBytes: quota})
	defer clus.Terminate(t)
	ctx := context.Background()
	c := clus.Client(0)
	ep := clus.Members[0].GRPCURL
	const key = "q"
	const kvOverhead = 256

	// size + cost == quota: refused (strict <), with the NOSPACE alarm raised
	sz := stableSize(t, c, ep)
	v := int(quota - sz - kvOverhead - int64(len(key)))
	_, err := c.Put(ctx, key, strings.Repeat("x", v))
	t.Logf("equal: size=%d cost=%d err=%v", sz, kvOverhead+len(key)+v, err)
	if !errors.Is(err, rpctypes.ErrNoSpace) {
		t.Errorf("size+cost == quota: want ErrNoSpace, got %v", err)
	}
	a, _ := c.AlarmList(ctx)
	t.Logf("alarms after the refusal: %v", a.Alarms)
	disarm(t, c)

	// a Txn is charged the larger branch: a small success branch, a failure branch at the quota
	sz = stableSize(t, c, ep)
	v = int(quota - sz - kvOverhead - int64(len(key)))
	_, err = c.Txn(ctx).Then(clientv3.OpPut("small", "s")).Else(clientv3.OpPut(key, strings.Repeat("x", v))).Commit()
	t.Logf("txn max-branch: size=%d err=%v", sz, err)
	if !errors.Is(err, rpctypes.ErrNoSpace) {
		t.Errorf("Txn charged its larger branch: want ErrNoSpace, got %v", err)
	}
	disarm(t, c)

	// size + cost == quota - 1: accepted
	sz = stableSize(t, c, ep)
	v = int(quota-sz-kvOverhead-int64(len(key))) - 1
	_, err = c.Put(ctx, key, strings.Repeat("x", v))
	t.Logf("below: size=%d cost=%d err=%v", sz, kvOverhead+len(key)+v, err)
	if err != nil {
		t.Errorf("size+cost == quota-1: want success, got %v", err)
	}
}

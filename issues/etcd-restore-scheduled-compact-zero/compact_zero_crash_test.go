// Copyright 2026 The etcd Authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

package e2e

import (
	"context"
	"fmt"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"google.golang.org/grpc"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/tests/v3/framework/e2e"
)

// TestCompactZeroCrashCompactRevision: a member that crashes during a
// compaction at revision 0, after the compaction is persisted as scheduled and
// before it is recorded as finished, restarts with compact revision -1, while
// the members that finished it have 0. The members should agree.
func TestCompactZeroCrashCompactRevision(t *testing.T) {
	e2e.BeforeTest(t)

	ctx := t.Context()
	clus, err := e2e.NewEtcdProcessCluster(ctx, t,
		e2e.WithClusterSize(3),
		e2e.WithGoFailEnabled(true),
	)
	require.NoError(t, err)
	t.Cleanup(func() { clus.Stop() })

	leaderIdx := clus.WaitLeader(t)
	targetIdx := (leaderIdx + 1) % clus.Cfg.ClusterSize

	cli := newClient(t, clus.Procs[targetIdx].EndpointsGRPC(), e2e.ClientConfig{})
	putResp, err := cli.Put(ctx, "foo", "bar")
	require.NoError(t, err)
	rev := putResp.Header.Revision

	// The target member crashes in the compaction job (as in TestReproduce17780).
	require.NoError(t, clus.Procs[targetIdx].Failpoints().SetupHTTP(ctx, "compactBeforeSetFinishedCompact", `panic`))
	_, err = cli.Compact(ctx, 0, clientv3.WithCompactPhysical())
	require.Error(t, err)
	require.NoError(t, clus.Procs[targetIdx].Restart(ctx))

	compactRevs := make([]int64, len(clus.Procs))
	for i, proc := range clus.Procs {
		c := newClient(t, proc.EndpointsGRPC(), e2e.ClientConfig{})
		resp, err := c.HashKV(ctx, proc.EndpointsGRPC()[0], rev)
		require.NoError(t, err)
		compactRevs[i] = resp.CompactRevision
	}
	t.Logf("compact revisions: %v (member %d restarted)", compactRevs, targetIdx)
	assert.Equalf(t, compactRevs[leaderIdx], compactRevs[targetIdx],
		"the restarted member's compact revision should be the leader's")

	// The members that finished the compaction at 0 refuse it again.
	_, err = cli.Compact(ctx, 0)
	assert.Errorf(t, err, "Compact(0) through the restarted member should be refused as compacted")
}

// TestCompactZeroCrashCorruptAlarm: with the periodic corruption check on, the
// same crash makes the check raise a corruption alarm, which stops writes,
// once the restarted member is the leader, although no member's data differs.
// The check's period is long enough for the leadership to move to the
// restarted member before the first check: on the other members, HashKV of
// revision 0 after Compact(0) has a bug of its own.
func TestCompactZeroCrashCorruptAlarm(t *testing.T) {
	e2e.BeforeTest(t)

	ctx := t.Context()
	clus, err := e2e.NewEtcdProcessCluster(ctx, t,
		e2e.WithClusterSize(3),
		e2e.WithGoFailEnabled(true),
		e2e.WithCorruptCheckTime(10*time.Second),
	)
	require.NoError(t, err)
	t.Cleanup(func() { clus.Stop() })

	leaderIdx := clus.WaitLeader(t)
	targetIdx := (leaderIdx + 1) % clus.Cfg.ClusterSize

	cli := newClient(t, clus.Procs[targetIdx].EndpointsGRPC(), e2e.ClientConfig{})
	_, err = cli.Put(ctx, "foo", "bar")
	require.NoError(t, err)

	require.NoError(t, clus.Procs[targetIdx].Failpoints().SetupHTTP(ctx, "compactBeforeSetFinishedCompact", `panic`))
	_, err = cli.Compact(ctx, 0, clientv3.WithCompactPhysical())
	require.Error(t, err)
	require.NoError(t, clus.Procs[targetIdx].Restart(ctx))

	// The restarted member becomes the leader.
	st, err := cli.Status(ctx, clus.Procs[targetIdx].EndpointsGRPC()[0])
	require.NoError(t, err)
	leaderIdx = clus.WaitLeader(t)
	leaderCli := newClient(t, clus.Procs[leaderIdx].EndpointsGRPC(), e2e.ClientConfig{})
	_, err = leaderCli.MoveLeader(ctx, st.Header.MemberId)
	require.NoError(t, err)
	require.Equal(t, targetIdx, clus.WaitLeader(t))

	time.Sleep(12 * time.Second) // at least one check by the restarted member

	alarms, err := cli.AlarmList(ctx)
	require.NoError(t, err)
	assert.Emptyf(t, alarms.Alarms, "no member's data differs, so no alarm should be raised")
	_, err = cli.Put(ctx, "foo", "baz")
	assert.NoErrorf(t, err, "writes should be accepted")
}

// TestCompactZeroCrashTxnDiverges: after the same crash, the members' data
// diverges through the public API. A write transaction holding a read at
// revision -1 is refused as compacted by the members at compact revision 0
// and applied by the restarted member at -1, so its writes exist on one member
// only. Every member should apply a committed transaction the same way.
func TestCompactZeroCrashTxnDiverges(t *testing.T) {
	e2e.BeforeTest(t)

	ctx := t.Context()
	clus, err := e2e.NewEtcdProcessCluster(ctx, t,
		e2e.WithClusterSize(3),
		e2e.WithGoFailEnabled(true),
	)
	require.NoError(t, err)
	t.Cleanup(func() { clus.Stop() })

	leaderIdx := clus.WaitLeader(t)
	targetIdx := (leaderIdx + 1) % clus.Cfg.ClusterSize

	cli := newClient(t, clus.Procs[targetIdx].EndpointsGRPC(), e2e.ClientConfig{})
	_, err = cli.Put(ctx, "foo", "bar")
	require.NoError(t, err)

	require.NoError(t, clus.Procs[targetIdx].Failpoints().SetupHTTP(ctx, "compactBeforeSetFinishedCompact", `panic`))
	_, err = cli.Compact(ctx, 0, clientv3.WithCompactPhysical())
	require.Error(t, err)
	require.NoError(t, clus.Procs[targetIdx].Restart(ctx))

	// A client of the restarted member that records the read revision the
	// transaction carries on the wire.
	var wireRevs []int64
	txnCli, err := clientv3.New(clientv3.Config{
		Endpoints:   clus.Procs[targetIdx].EndpointsGRPC(),
		DialTimeout: 5 * time.Second,
		DialOptions: []grpc.DialOption{grpc.WithChainUnaryInterceptor(
			func(ctx context.Context, method string, req, reply any, cc *grpc.ClientConn, invoker grpc.UnaryInvoker, opts ...grpc.CallOption) error {
				if txn, ok := req.(*pb.TxnRequest); ok {
					for _, op := range txn.Success {
						if r := op.GetRequestRange(); r != nil {
							wireRevs = append(wireRevs, r.Revision)
						}
					}
				}
				return invoker(ctx, method, req, reply, cc, opts...)
			})},
	})
	require.NoError(t, err)
	t.Cleanup(func() { txnCli.Close() })

	txnResp, err := txnCli.Txn(ctx).Then(
		clientv3.OpGet("foo", clientv3.WithRev(-1)),
		clientv3.OpPut("c", "x"),
		clientv3.OpDelete("foo"),
	).Commit()
	if err == nil {
		t.Logf("txn through the restarted member %d: read revision on the wire %v, succeeded at revision %d",
			targetIdx, wireRevs, txnResp.Header.Revision)
	} else {
		t.Logf("txn through the restarted member %d: read revision on the wire %v, error %v", targetIdx, wireRevs, err)
	}
	require.Equal(t, []int64{-1}, wireRevs)

	// Every member applies the transaction's entry.
	st, err := cli.Status(ctx, clus.Procs[targetIdx].EndpointsGRPC()[0])
	require.NoError(t, err)
	applied := st.RaftAppliedIndex
	clis := make([]*clientv3.Client, len(clus.Procs))
	for i, proc := range clus.Procs {
		clis[i] = newClient(t, proc.EndpointsGRPC(), e2e.ClientConfig{})
		require.Eventually(t, func() bool {
			st, err := clis[i].Status(ctx, proc.EndpointsGRPC()[0])
			return err == nil && st.RaftAppliedIndex >= applied
		}, 10*time.Second, 50*time.Millisecond)
	}

	// Each member's own data, read locally.
	state := func(i int) string {
		c, err := clis[i].Get(ctx, "c", clientv3.WithSerializable())
		require.NoError(t, err)
		foo, err := clis[i].Get(ctx, "foo", clientv3.WithSerializable())
		require.NoError(t, err)
		show := func(r *clientv3.GetResponse) string {
			if len(r.Kvs) == 0 {
				return "absent"
			}
			return fmt.Sprintf("%q@%d", r.Kvs[0].Value, r.Kvs[0].ModRevision)
		}
		return fmt.Sprintf("c=%s foo=%s revision=%d", show(c), show(foo), foo.Header.Revision)
	}
	states := make([]string, len(clus.Procs))
	for i := range clus.Procs {
		states[i] = state(i)
		t.Logf("member %d after the txn: %s", i, states[i])
	}
	for i := range clus.Procs {
		assert.Equalf(t, states[leaderIdx], states[i], "member %d should have the leader's data", i)
	}

	// The divergence compounds: an ordinary transaction, the same on every
	// member, takes a different branch on the restarted member.
	_, err = cli.Txn(ctx).If(clientv3.Compare(clientv3.ModRevision("c"), "=", 0)).
		Then(clientv3.OpPut("d", "c-absent")).
		Else(clientv3.OpPut("d", "c-present")).Commit()
	require.NoError(t, err)
	st, err = cli.Status(ctx, clus.Procs[targetIdx].EndpointsGRPC()[0])
	require.NoError(t, err)
	applied = st.RaftAppliedIndex
	ds := make([]string, len(clus.Procs))
	for i, proc := range clus.Procs {
		require.Eventually(t, func() bool {
			st, err := clis[i].Status(ctx, proc.EndpointsGRPC()[0])
			return err == nil && st.RaftAppliedIndex >= applied
		}, 10*time.Second, 50*time.Millisecond)
		d, err := clis[i].Get(ctx, "d", clientv3.WithSerializable())
		require.NoError(t, err)
		require.Len(t, d.Kvs, 1)
		ds[i] = fmt.Sprintf("d=%q@%d revision=%d", d.Kvs[0].Value, d.Kvs[0].ModRevision, d.Header.Revision)
		t.Logf("member %d after the second txn: %s", i, ds[i])
	}
	for i := range clus.Procs {
		assert.Equalf(t, ds[leaderIdx], ds[i], "member %d should have the leader's data", i)
	}
}

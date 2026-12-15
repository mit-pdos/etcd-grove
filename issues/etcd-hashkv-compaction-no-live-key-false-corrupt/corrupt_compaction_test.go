package integration

import (
	"context"
	"fmt"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"go.etcd.io/etcd/api/v3/etcdserverpb"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

// TestPeriodicCheckNoFalseAlarmDuringCompaction: a member whose scheduled compaction is still
// deleting revisions (its compaction batches are small and far apart, a per-member setting) answers
// HashKV at a revision above the compaction with a different hash than its peers that have finished
// the same compaction, when no key is live at that revision; the leader's periodic corruption check
// then raises a CORRUPT alarm on a cluster whose members hold the same data.
func TestPeriodicCheckNoFalseAlarmDuringCompaction(t *testing.T) {
	integration.BeforeTest(t)

	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 3})
	defer clus.Terminate(t)

	// member 2 compacts one revision per batch, an hour apart (--experimental-compaction-batch-limit,
	// --experimental-compaction-sleep-interval)
	m := clus.Members[2]
	m.Stop(t)
	m.CompactionBatchLimit = 1
	m.CompactionSleepInterval = time.Hour
	require.NoError(t, m.Restart(t))
	clus.WaitLeader(t)

	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()
	cc := clus.Client(0)
	for i := 0; i < 10; i++ {
		_, err := cc.Put(ctx, fmt.Sprintf("k%d", i), "v")
		require.NoError(t, err)
	}
	// every key deleted: no key is live from here on
	dresp, err := cc.Delete(ctx, "k", clientv3.WithPrefix())
	require.NoError(t, err)
	compactRev := dresp.Header.Revision
	_, err = cc.Put(ctx, "x", "v")
	require.NoError(t, err)
	dresp, err = cc.Delete(ctx, "x")
	require.NoError(t, err)
	rev := dresp.Header.Revision
	_, err = cc.Compact(ctx, compactRev)
	require.NoError(t, err)

	// every member's HashKV at rev, once it has applied the compaction
	type answer struct {
		hash       uint32
		compactRev int64
	}
	answers := make([]answer, len(clus.Members))
	for i, mb := range clus.Members {
		require.Eventually(t, func() bool {
			resp, err := clus.Client(i).HashKV(ctx, mb.GRPCURL, rev)
			if err != nil || resp.CompactRevision != compactRev {
				return false
			}
			answers[i] = answer{resp.Hash, resp.CompactRevision}
			return true
		}, 10*time.Second, 50*time.Millisecond)
	}
	t.Logf("HashKV at revision %d (compaction revision %d): %+v", rev, compactRev, answers)
	for i := range answers {
		assert.Equalf(t, answers[0], answers[i], "members 0 and %d disagree on HashKV at the same revision and compaction revision", i)
	}

	// the leader's periodic corruption check (etcd's monitorKVHash) raises no alarm
	leader := clus.WaitLeader(t)
	require.NoError(t, clus.Members[leader].Server.CorruptionChecker().PeriodicCheck())
	time.Sleep(time.Second)
	alarms, err := cc.AlarmList(ctx)
	require.NoError(t, err)
	assert.Equal(t, []*etcdserverpb.AlarmMember(nil), alarms.Alarms, "alarms after the periodic check")
}

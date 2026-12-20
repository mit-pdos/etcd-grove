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

package integration

import (
	"context"
	"fmt"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

// TestPeriodicCheckNoFalseAlarmAfterCompactZero: on a never-compacted cluster, a client's
// Compact(0) is accepted and stores a hash of the empty revision 0 on every member that applies
// it. The leader's periodic corruption check then answers its own HashByRev(0) (the latest
// revision) with that stored hash, at revision 0 with compaction revision -1, and asks its peers
// for revision 0: a follower that has not applied the compaction yet (here, cut off from the
// others) answers with the hash of its current keys, also with compaction revision -1, and the
// leader raises a CORRUPT alarm on a cluster whose members hold the same data.
func TestPeriodicCheckNoFalseAlarmAfterCompactZero(t *testing.T) {
	integration.BeforeTest(t)

	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 3})
	defer clus.Terminate(t)

	leader := clus.WaitLeader(t)
	f := (leader + 1) % 3
	other := (leader + 2) % 3

	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()
	cc := clus.Client(leader)
	var rev int64
	for i := 0; i < 3; i++ {
		resp, err := cc.Put(ctx, fmt.Sprintf("k%d", i), "v")
		require.NoError(t, err)
		rev = resp.Header.Revision
	}
	// every member has applied the puts
	for _, m := range clus.Members {
		require.Eventually(t, func() bool { return m.Server.KV().Rev() == rev }, 10*time.Second, 10*time.Millisecond)
	}

	// the follower f does not receive the compaction
	clus.Members[f].InjectPartition(t, clus.Members[leader], clus.Members[other])
	defer clus.Members[f].RecoverPartition(t, clus.Members[leader], clus.Members[other])

	_, err := cc.Compact(ctx, 0)
	require.NoError(t, err)
	hs := clus.Members[leader].Server.KV().HashStorage()
	require.Eventually(t, func() bool { return len(hs.Hashes()) > 0 }, 10*time.Second, 10*time.Millisecond)
	t.Logf("leader's stored hashes: %+v", hs.Hashes())

	// the leader's periodic corruption check (etcd's monitorKVHash) raises no alarm
	require.Equal(t, clus.Members[leader].Server.MemberID(), clus.Members[leader].Server.Leader())
	require.NoError(t, clus.Members[leader].Server.CorruptionChecker().PeriodicCheck())
	time.Sleep(time.Second)
	alarms, err := cc.AlarmList(ctx)
	require.NoError(t, err)
	assert.Equal(t, []*etcdserverpb.AlarmMember(nil), alarms.Alarms, "alarms after the periodic check")
}

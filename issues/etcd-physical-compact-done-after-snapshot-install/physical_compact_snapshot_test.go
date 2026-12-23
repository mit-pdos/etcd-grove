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
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/storage/schema"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

// TestV3PhysicalCompactDuringSnapshotInstall sends a physical compaction to a
// member that installs a snapshot from the leader before its compaction is
// done. If the request succeeds, the compacted revisions should be deleted.
func TestV3PhysicalCompactDuringSnapshotInstall(t *testing.T) {
	integration.BeforeTest(t)

	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 3, SnapshotCount: 10, SnapshotCatchUpEntries: 5})
	defer clus.Terminate(t)

	// Restart the members with a slow compaction, in place of a large store
	// (--compaction-batch-limit, --compaction-sleep-interval).
	for _, m := range clus.Members {
		m.Stop(t)
		m.CompactionBatchLimit, m.CompactionSleepInterval = 5, 2*time.Second
	}
	errc := make(chan error, len(clus.Members))
	for _, m := range clus.Members {
		go func() { errc <- m.Restart(t) }()
	}
	for range clus.Members {
		require.NoError(t, <-errc)
	}
	clus.WaitMembersForLeader(t, clus.Members)

	ctx := t.Context()
	for i := 0; i < 400; i++ {
		_, err := clus.Client(0).Put(ctx, "k", "v")
		require.NoError(t, err)
	}

	target := clus.Members[2]
	tcli, err := integration.NewClient(t, clientv3.Config{Endpoints: []string{target.GRPCURL}})
	require.NoError(t, err)
	defer tcli.Close()
	donec := make(chan error, 1)
	go func() {
		_, cerr := tcli.Compact(ctx, 390, clientv3.WithCompactPhysical())
		donec <- cerr
	}()
	time.Sleep(time.Second) // the compaction has started on the target

	// The target falls behind and catches up from a snapshot.
	target.InjectPartition(t, clus.Members[:2]...)
	clus.WaitMembersForLeader(t, clus.Members[:2])
	for i := 0; i < 60; i++ {
		pctx, cancel := context.WithTimeout(ctx, 5*time.Second)
		clus.Client(0).Put(pctx, "j", "v")
		cancel()
	}
	target.RecoverPartition(t, clus.Members[:2]...)

	select {
	case err = <-donec:
	case <-time.After(30 * time.Second):
		t.Fatal("the compaction request did not return")
	}
	if err != nil {
		return // it did not claim that the compaction is done
	}
	left := 0
	tx := target.Server.Backend().ConcurrentReadTx()
	tx.RLock()
	tx.UnsafeForEach(schema.Key, func(_, _ []byte) error { left++; return nil })
	tx.RUnlock()
	// About 75 revisions are above 390.
	require.Lessf(t, left, 150, "the physical compaction at 390 succeeded, but %d revisions are in the member's backend", left)
}

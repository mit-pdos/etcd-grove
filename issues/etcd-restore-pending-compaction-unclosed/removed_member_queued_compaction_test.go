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
	"errors"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

// TestV3QueuedPhysicalCompactOnRemovedMember removes a member while a physical
// compaction waits there behind a running one. The request should return.
func TestV3QueuedPhysicalCompactOnRemovedMember(t *testing.T) {
	integration.BeforeTest(t)

	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 3})
	// No deferred Terminate: a member whose request hangs does not close.

	// Restart the members with a slow compaction, in place of a large store
	// (--compaction-batch-limit, --compaction-sleep-interval).
	for _, m := range clus.Members {
		m.Stop(t)
		m.CompactionBatchLimit, m.CompactionSleepInterval = 5, time.Second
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
	cli := clus.Client(0)
	for i := 0; i < 400; i++ {
		_, err := cli.Put(ctx, "k", "v")
		require.NoError(t, err)
	}

	target := clus.Members[2]
	tcli, err := integration.NewClient(t, clientv3.Config{Endpoints: []string{target.GRPCURL}})
	require.NoError(t, err)
	_, err = tcli.Compact(ctx, 300) // runs for a minute
	require.NoError(t, err)
	donec := make(chan error, 1)
	go func() {
		_, cerr := tcli.Compact(ctx, 350, clientv3.WithCompactPhysical())
		donec <- cerr
	}()
	time.Sleep(time.Second)

	// The remove is refused until every member has been connected for a while.
	deadline := time.Now().Add(20 * time.Second)
	for {
		_, err = cli.MemberRemove(ctx, uint64(target.Server.MemberID()))
		if err == nil || !errors.Is(err, rpctypes.ErrUnhealthy) || time.Now().After(deadline) {
			break
		}
		time.Sleep(500 * time.Millisecond)
	}
	require.NoError(t, err)
	<-target.Server.StopNotify()

	select {
	case err = <-donec:
		t.Logf("the queued compaction returned: %v", err)
	case <-time.After(10 * time.Second):
		t.Fatal("the queued physical compaction has not returned 10s after the member stopped")
	}
	tcli.Close()
	clus.Terminate(t)
}

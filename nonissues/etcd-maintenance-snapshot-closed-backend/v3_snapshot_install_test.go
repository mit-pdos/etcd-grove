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
	"io"
	"sync"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	"go.etcd.io/etcd/tests/v3/framework/integration"
)

// Clients stream Maintenance.Snapshot from a follower while it installs the leader's snapshot.
func TestV3MaintenanceSnapshotDuringInstall(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 3, SnapshotCount: 10, SnapshotCatchUpEntries: 5})
	defer clus.Terminate(t)
	lead := clus.WaitLeader(t)
	follower := clus.Members[(lead+1)%3]
	others := []*integration.Member{clus.Members[lead], clus.Members[(lead+2)%3]}
	follower.InjectPartition(t, others...)
	for i := 0; i < 20; i++ {
		_, err := clus.Client(lead).Put(t.Context(), "foo", "bar")
		require.NoError(t, err)
	}
	ctx, cancel := context.WithCancel(t.Context())
	var wg sync.WaitGroup
	for range 8 {
		wg.Go(func() {
			for ctx.Err() == nil {
				if r, err := follower.Client.Snapshot(ctx); err == nil {
					io.Copy(io.Discard, r)
					r.Close()
				}
			}
		})
	}
	follower.RecoverPartition(t, others...)
	_, err := follower.Client.Get(t.Context(), "foo")
	time.Sleep(time.Second)
	cancel()
	wg.Wait()
	require.NoError(t, err)
}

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
	"errors"
	"fmt"
	"io"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

// TestV3RemovedMemberStopsDuringSnapshot removes a member while a client has
// stopped reading a snapshot from it. The removed member should still stop.
func TestV3RemovedMemberStopsDuringSnapshot(t *testing.T) {
	integration.BeforeTest(t)

	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 3})
	defer clus.Terminate(t)

	ctx := t.Context()
	cli := clus.Client(0)
	for i := 0; i < 60; i++ {
		_, err := cli.Put(ctx, fmt.Sprintf("k%d", i), string(make([]byte, 1<<20)))
		require.NoError(t, err)
	}

	target := clus.Members[2]
	tcli, err := integration.NewClient(t, clientv3.Config{Endpoints: []string{target.GRPCURL}})
	require.NoError(t, err)
	defer tcli.Close()

	sctx, cancel := context.WithCancel(ctx)
	defer cancel()
	rd, err := tcli.Snapshot(sctx)
	require.NoError(t, err)
	// Read the start of the snapshot, then no more, as when the disk it is saved to stalls.
	_, err = io.ReadFull(rd, make([]byte, 1024))
	require.NoError(t, err)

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

	select {
	case <-target.Server.StopNotify():
	case <-time.After(20 * time.Second):
		t.Error("the removed member has not stopped 20s after its removal")
	}

	// It stops once the client goes away.
	cancel()
	rd.Close()
	<-target.Server.StopNotify()
	target.Terminate(t)
	clus.Members = clus.Members[:2]
}

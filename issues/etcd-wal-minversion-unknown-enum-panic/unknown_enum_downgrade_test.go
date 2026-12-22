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
	"sync"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

// TestDowngradeAfterUnknownEnumValue asks for the alarms of a type no etcd
// knows (a read, which goes through raft), then downgrades the cluster by one minor version: the storage
// migration must not crash the member.
func TestDowngradeAfterUnknownEnumValue(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 1})
	defer clus.Terminate(t)

	ctx, cancel := context.WithTimeout(context.Background(), 60*time.Second)
	defer cancel()
	mc := pb.NewMaintenanceClient(clus.Client(0).ActiveConnection())

	require.Eventually(t, func() bool {
		cv, sv := clus.Members[0].Server.ClusterVersion(), clus.Members[0].Server.StorageVersion()
		return cv != nil && sv != nil && cv.Equal(sv)
	}, 20*time.Second, 50*time.Millisecond)

	_, err := mc.Alarm(ctx, &pb.AlarmRequest{Action: pb.AlarmRequest_GET, Alarm: pb.AlarmType(99)})
	require.NoError(t, err)

	cur := clus.Members[0].Server.ClusterVersion()
	target := fmt.Sprintf("%d.%d.0", cur.Major(), cur.Minor()-1)
	_, err = mc.Downgrade(ctx, &pb.DowngradeRequest{Action: pb.DowngradeRequest_ENABLE, Version: target})
	require.NoError(t, err)

	// The migration reads the log from the latest snapshot on, and a
	// downgrade forces a snapshot: keep the client asking.
	stopc := make(chan struct{})
	var wg sync.WaitGroup
	for range 32 {
		wg.Go(func() {
			for {
				select {
				case <-stopc:
					return
				default:
					_, _ = mc.Alarm(ctx, &pb.AlarmRequest{Action: pb.AlarmRequest_GET, Alarm: pb.AlarmType(99)})
				}
			}
		})
	}
	defer func() { close(stopc); wg.Wait() }()

	// The version monitor migrates the storage within a few seconds.
	require.Eventually(t, func() bool {
		v := clus.Members[0].Server.StorageVersion()
		return v != nil && v.Minor() == cur.Minor()-1
	}, 40*time.Second, 200*time.Millisecond)
}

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

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

// TestV3AlarmUnknownAction sends the Maintenance service an AlarmRequest whose Action is
// not GET, ACTIVATE or DEACTIVATE (proto3 enums are open: any int32 decodes). With auth
// disabled the request is proposed and applied; the applier's Alarm answers (nil, nil) for
// it, so EtcdServer.Alarm returns a nil *AlarmResponse with a nil error, and the gRPC
// handler maintenanceServer.Alarm dereferences it (resp.Header): the member panics.
func TestV3AlarmUnknownAction(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 1})
	defer clus.Terminate(t)

	mc := integration.ToGRPC(clus.RandClient()).Maintenance
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	resp, err := mc.Alarm(ctx, &pb.AlarmRequest{Action: pb.AlarmRequest_AlarmAction(3)})
	if err != nil {
		t.Logf("Alarm(Action=3) error: %v", err)
	} else {
		t.Logf("Alarm(Action=3) response: %v", resp)
	}
	// the member is still up
	kvc := integration.ToGRPC(clus.RandClient()).KV
	if _, err := kvc.Range(ctx, &pb.RangeRequest{Key: []byte("foo")}); err != nil {
		t.Fatalf("member not serving after Alarm(Action=3): %v", err)
	}
}

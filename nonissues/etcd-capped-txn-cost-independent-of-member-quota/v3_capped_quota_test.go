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
	"testing"

	"github.com/stretchr/testify/require"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

func putTxn(key, val []byte) *pb.TxnRequest {
	return &pb.TxnRequest{
		Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestPut{
			RequestPut: &pb.PutRequest{Key: key, Value: val}}}},
	}
}

// TestV3CappedTxnIndependentOfQuotaConfig checks that, once a NOSPACE alarm is
// active, every member refuses a Txn that writes and a Put alike, whatever its own
// --quota-backend-bytes (a negative one disables the member's quota), so that the
// members' stores stay the same.
func TestV3CappedTxnIndependentOfQuotaConfig(t *testing.T) {
	for _, tc := range []struct {
		name   string
		quotas []int64
	}{
		{"mixed", []int64{-1, 0, 0}},
		{"all-disabled", []int64{-1, -1, -1}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			integration.BeforeTest(t)
			clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 3})
			defer clus.Terminate(t)
			for i, q := range tc.quotas {
				if q == 0 {
					continue
				}
				clus.Members[i].QuotaBackendBytes = q
				clus.Members[i].Stop(t)
				clus.Members[i].Restart(t)
			}
			clus.WaitMembersForLeader(t, clus.Members)
			for i := range clus.Members {
				waitForRestart(t, integration.ToGRPC(clus.Client(i)).KV)
			}

			mt := integration.ToGRPC(clus.Client(0)).Maintenance
			_, err := mt.Alarm(t.Context(), &pb.AlarmRequest{
				MemberID: 123, Action: pb.AlarmRequest_ACTIVATE, Alarm: pb.AlarmType_NOSPACE,
			})
			require.NoError(t, err)

			key := []byte("k")
			for i := range clus.Members {
				kvc := integration.ToGRPC(clus.Client(i)).KV
				_, err = kvc.Put(t.Context(), &pb.PutRequest{Key: key, Value: []byte("put")})
				require.ErrorIs(t, err, rpctypes.ErrGRPCNoSpace, "member %d: Put", i)
				_, err = kvc.Txn(t.Context(), putTxn(key, []byte("txn")))
				require.ErrorIs(t, err, rpctypes.ErrGRPCNoSpace, "member %d: Txn with a put", i)
			}
			// a barrier: a linearizable read through each member, then serializable reads
			for i := range clus.Members {
				kvc := integration.ToGRPC(clus.Client(i)).KV
				_, err = kvc.Range(t.Context(), &pb.RangeRequest{Key: key})
				require.NoError(t, err)
				resp, err := kvc.Range(t.Context(), &pb.RangeRequest{Key: key, Serializable: true})
				require.NoError(t, err)
				require.Emptyf(t, resp.Kvs, "member %d stored the refused write", i)
			}
		})
	}
}

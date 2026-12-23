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

package grpcproxy

import (
	"context"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

func TestKVProxySerializableRangeAfterNestedTxn(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 1})
	defer clus.Terminate(t)
	proxy := newKVProxyServer([]string{clus.Members[0].GRPCURL}, t)
	defer proxy.close()
	client, err := integration.NewClient(t, clientv3.Config{
		Endpoints:   []string{proxy.l.Addr().String()},
		DialTimeout: 5 * time.Second,
	})
	require.NoError(t, err)
	defer client.Close()

	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()
	member := clus.Client(0)
	before, err := member.Get(ctx, "a", clientv3.WithRange("c"))
	require.NoError(t, err)
	require.Empty(t, before.Kvs)

	// Both puts commit in one revision. The range between them can see
	// just "a" during the transaction, but that state is never committed.
	txn, err := client.Txn(ctx).Then(
		clientv3.OpPut("a", "1"),
		clientv3.OpGet("a", clientv3.WithRange("c")),
		clientv3.OpTxn(nil, []clientv3.Op{clientv3.OpPut("b", "1")}, nil),
	).Commit()
	require.NoError(t, err)
	require.True(t, txn.Succeeded)
	require.Equal(t, before.Header.Revision+1, txn.Header.Revision)
	after, err := member.Get(ctx, "a", clientv3.WithRange("c"), clientv3.WithRev(txn.Header.Revision))
	require.NoError(t, err)
	require.Len(t, after.Kvs, 2)
	for _, kv := range after.Kvs {
		require.Equal(t, txn.Header.Revision, kv.CreateRevision)
	}

	// A serializable read may be stale, but it must see a committed snapshot.
	got, err := client.Get(ctx, "a", clientv3.WithRange("c"), clientv3.WithSerializable())
	require.NoError(t, err)
	keys := make([]string, len(got.Kvs))
	for i, kv := range got.Kvs {
		keys[i] = string(kv.Key)
	}
	require.Contains(t, [][]string{{}, {"a", "b"}}, keys,
		"serializable range at revision %d returned %q, which was never committed", got.Header.Revision, keys)
}

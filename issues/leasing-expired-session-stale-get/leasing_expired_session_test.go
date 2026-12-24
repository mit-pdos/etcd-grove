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

package lease_test

import (
	"testing"

	"github.com/stretchr/testify/require"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/client/v3/leasing"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

// TestLeasingExpiredSessionStaleGet checks that once the session lease of a leasing
// KV has ended on etcd and another client has written a key it held, it does not
// return the old value.
func TestLeasingExpiredSessionStaleGet(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 1})
	defer clus.Terminate(t)

	cli, err := integration.NewClient(t, clientv3.Config{Endpoints: clus.Client(0).Endpoints()})
	require.NoError(t, err)
	defer cli.Close()
	kv := clus.Client(0)
	_, err = kv.Put(t.Context(), "k", "v1")
	require.NoError(t, err)

	lkv1, closeLKV1, err := leasing.NewKV(cli, "pfx/")
	require.NoError(t, err)
	defer closeLKV1()
	lkv2, closeLKV2, err := leasing.NewKV(kv, "pfx/")
	require.NoError(t, err)
	defer closeLKV2()
	_, err = lkv1.Get(t.Context(), "k")
	require.NoError(t, err)

	// lkv1's session lease ends on etcd (revoked here, as when it expires); lkv1
	// learns of it only at its next keep-alive.
	rec, err := kv.Get(t.Context(), "pfx/k")
	require.NoError(t, err)
	require.Len(t, rec.Kvs, 1)
	_, err = kv.Revoke(t.Context(), clientv3.LeaseID(rec.Kvs[0].Lease))
	require.NoError(t, err)

	_, err = lkv2.Put(t.Context(), "k", "v2")
	require.NoError(t, err)
	resp, err := lkv1.Get(t.Context(), "k")
	require.NoError(t, err)
	require.Equalf(t, "v2", string(resp.Kvs[0].Value), "expected the value the completed Put wrote")
}

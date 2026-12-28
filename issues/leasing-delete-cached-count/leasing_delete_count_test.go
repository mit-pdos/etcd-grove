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

	"go.etcd.io/etcd/client/v3/leasing"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

// TestLeasingDeleteCachedCount checks that a Get of a key deleted through the
// leasing KV that caches it reports as many keys as it returns.
func TestLeasingDeleteCachedCount(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 1})
	defer clus.Terminate(t)

	lkv, closeLKV, err := leasing.NewKV(clus.Client(0), "pfx/")
	require.NoError(t, err)
	defer closeLKV()

	_, err = clus.Client(0).Put(t.Context(), "k", "abc")
	require.NoError(t, err)
	// cache k
	_, err = lkv.Get(t.Context(), "k")
	require.NoError(t, err)
	_, err = lkv.Delete(t.Context(), "k")
	require.NoError(t, err)

	want, err := clus.Client(0).Get(t.Context(), "k")
	require.NoError(t, err)
	got, err := lkv.Get(t.Context(), "k")
	require.NoError(t, err)
	require.Empty(t, got.Kvs)
	require.Equalf(t, want.Count, got.Count, "expected the leasing KV's Count of the deleted key to be etcd's")
}

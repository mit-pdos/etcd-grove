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
	"context"
	"sync/atomic"
	"testing"

	"github.com/stretchr/testify/require"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/client/v3/leasing"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

// TestLeasingPutLostResponseOnce checks that a Put of a cached key whose response is
// lost is applied at most once.
func TestLeasingPutLostResponseOnce(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 1})
	defer clus.Terminate(t)

	cli, err := integration.NewClient(t, clientv3.Config{Endpoints: clus.Client(0).Endpoints()})
	require.NoError(t, err)
	defer cli.Close()
	kv := clus.Client(0)
	_, err = kv.Put(t.Context(), "k", "v1")
	require.NoError(t, err)

	lostKV := &lostResponseKV{KV: cli.KV}
	cli.KV = lostKV
	lkv, closeLKV, err := leasing.NewKV(cli, "pfx/")
	require.NoError(t, err)
	defer closeLKV()
	_, err = lkv.Get(t.Context(), "k") // caches k: the Put takes the holder's path
	require.NoError(t, err)

	lostKV.lose.Store(true)
	_, err = lkv.Put(t.Context(), "k", "v2")
	t.Logf("Put returned %v", err)
	resp, err := kv.Get(t.Context(), "k")
	require.NoError(t, err)
	require.Equalf(t, int64(2), resp.Kvs[0].Version, "expected the Put applied once")
}

// lostResponseKV commits the first transaction after lose is set and returns
// Unavailable in place of its response.
type lostResponseKV struct {
	clientv3.KV
	lose atomic.Bool
}

func (kv *lostResponseKV) Txn(ctx context.Context) clientv3.Txn {
	return &lostResponseTxn{Txn: kv.KV.Txn(ctx), kv: kv}
}

type lostResponseTxn struct {
	clientv3.Txn
	kv *lostResponseKV
}

func (txn *lostResponseTxn) If(cs ...clientv3.Cmp) clientv3.Txn {
	txn.Txn = txn.Txn.If(cs...)
	return txn
}

func (txn *lostResponseTxn) Then(ops ...clientv3.Op) clientv3.Txn {
	txn.Txn = txn.Txn.Then(ops...)
	return txn
}

func (txn *lostResponseTxn) Else(ops ...clientv3.Op) clientv3.Txn {
	txn.Txn = txn.Txn.Else(ops...)
	return txn
}

func (txn *lostResponseTxn) Commit() (*clientv3.TxnResponse, error) {
	resp, err := txn.Txn.Commit()
	if err == nil && txn.kv.lose.CompareAndSwap(true, false) {
		return nil, status.Error(codes.Unavailable, "error reading from server: EOF")
	}
	return resp, err
}

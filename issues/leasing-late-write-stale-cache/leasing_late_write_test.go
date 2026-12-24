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
	"time"

	"github.com/stretchr/testify/require"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/client/v3/leasing"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

// TestLeasingLateWriteStaleCache checks that a write by the client holding a key,
// which timed out and commits later, does not stay hidden behind the client's cache.
func TestLeasingLateWriteStaleCache(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 1})
	defer clus.Terminate(t)

	cli, err := integration.NewClient(t, clientv3.Config{Endpoints: clus.Client(0).Endpoints()})
	require.NoError(t, err)
	defer cli.Close()
	kv := clus.Client(0)
	_, err = kv.Put(t.Context(), "k", "v1")
	require.NoError(t, err)

	lateKV := &lateTxnKV{KV: cli.KV, release: make(chan struct{}), done: make(chan error, 1)}
	cli.KV = lateKV
	lkv, closeLKV, err := leasing.NewKV(cli, "pfx/")
	require.NoError(t, err)
	defer closeLKV()
	_, err = lkv.Get(t.Context(), "k")
	require.NoError(t, err)

	// The holder's write times out while its request is still on the way.
	lateKV.late.Store(true)
	ctx, cancel := context.WithTimeout(t.Context(), 100*time.Millisecond)
	_, err = lkv.Txn(ctx).Then(clientv3.OpPut("k", "v2")).Commit()
	cancel()
	require.ErrorIs(t, err, context.DeadlineExceeded)

	// Past its 2s back-off the holder caches the key again, then the write commits.
	time.Sleep(2500 * time.Millisecond)
	resp, err := lkv.Get(t.Context(), "k")
	require.NoError(t, err)
	require.Equal(t, "v1", string(resp.Kvs[0].Value))
	close(lateKV.release)
	require.NoError(t, <-lateKV.done)

	want, err := kv.Get(t.Context(), "k")
	require.NoError(t, err)
	require.Equal(t, "v2", string(want.Kvs[0].Value))
	got, err := lkv.Get(t.Context(), "k")
	require.NoError(t, err)
	require.Equalf(t, "v2", string(got.Kvs[0].Value), "expected the leasing KV to return etcd's value")
}

// lateTxnKV sends the first transaction committed after late is set only once release is
// closed; its caller gets its context's error, as from a slow network.
type lateTxnKV struct {
	clientv3.KV
	late    atomic.Bool
	release chan struct{}
	done    chan error
}

func (kv *lateTxnKV) Txn(ctx context.Context) clientv3.Txn {
	return &lateTxn{Txn: kv.KV.Txn(context.WithoutCancel(ctx)), ctx: ctx, kv: kv}
}

type lateTxn struct {
	clientv3.Txn
	ctx context.Context
	kv  *lateTxnKV
}

func (txn *lateTxn) If(cs ...clientv3.Cmp) clientv3.Txn {
	txn.Txn = txn.Txn.If(cs...)
	return txn
}

func (txn *lateTxn) Then(ops ...clientv3.Op) clientv3.Txn {
	txn.Txn = txn.Txn.Then(ops...)
	return txn
}

func (txn *lateTxn) Else(ops ...clientv3.Op) clientv3.Txn {
	txn.Txn = txn.Txn.Else(ops...)
	return txn
}

func (txn *lateTxn) Commit() (*clientv3.TxnResponse, error) {
	if !txn.kv.late.CompareAndSwap(true, false) {
		return txn.Txn.Commit()
	}
	go func() {
		<-txn.kv.release
		_, err := txn.Txn.Commit()
		txn.kv.done <- err
	}()
	<-txn.ctx.Done()
	return nil, txn.ctx.Err()
}

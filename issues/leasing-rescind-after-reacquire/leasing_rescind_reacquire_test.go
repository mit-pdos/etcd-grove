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

// TestLeasingRescindAfterReacquire checks that a leasing KV whose release of a key is
// slow does not keep serving the key from its cache once the release commits.
func TestLeasingRescindAfterReacquire(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 1})
	defer clus.Terminate(t)

	cli, err := integration.NewClient(t, clientv3.Config{Endpoints: clus.Client(0).Endpoints()})
	require.NoError(t, err)
	defer cli.Close()
	kv := clus.Client(0)
	_, err = kv.Put(t.Context(), "k", "v1")
	require.NoError(t, err)

	slowKV := &slowDeleteKV{KV: cli.KV, waiting: make(chan struct{}), release: make(chan struct{})}
	cli.KV = slowKV
	lkv1, closeLKV1, err := leasing.NewKV(cli, "pfx/")
	require.NoError(t, err)
	defer closeLKV1()
	lkv2, closeLKV2, err := leasing.NewKV(kv, "pfx/")
	require.NoError(t, err)
	defer closeLKV2()
	_, err = lkv1.Get(t.Context(), "k")
	require.NoError(t, err)

	// lkv2 asks for the key; lkv1 evicts it, but its delete of the leasing key is slow.
	putc := make(chan error, 1)
	go func() {
		_, perr := lkv2.Put(t.Context(), "k", "v2")
		putc <- perr
	}()
	<-slowKV.waiting
	// Past the 2s back-off, lkv1 acquires the key again: the leasing key is still its own.
	time.Sleep(2500 * time.Millisecond)
	_, err = lkv1.Get(t.Context(), "k")
	require.NoError(t, err)
	close(slowKV.release)
	require.NoError(t, <-putc)

	require.Eventuallyf(t, func() bool {
		resp, err := lkv1.Get(t.Context(), "k")
		return err == nil && string(resp.Kvs[0].Value) == "v2"
	}, 5*time.Second, 50*time.Millisecond, "expected the leasing KV to return the value the completed Put wrote")
}

// slowDeleteKV holds the first transaction that deletes a key until release is closed.
type slowDeleteKV struct {
	clientv3.KV
	held             atomic.Bool
	waiting, release chan struct{}
}

func (kv *slowDeleteKV) Txn(ctx context.Context) clientv3.Txn {
	return &slowDeleteTxn{Txn: kv.KV.Txn(ctx), kv: kv}
}

type slowDeleteTxn struct {
	clientv3.Txn
	kv  *slowDeleteKV
	del bool
}

func (txn *slowDeleteTxn) If(cs ...clientv3.Cmp) clientv3.Txn {
	txn.Txn = txn.Txn.If(cs...)
	return txn
}

func (txn *slowDeleteTxn) Then(ops ...clientv3.Op) clientv3.Txn {
	txn.del = ops[0].IsDelete()
	txn.Txn = txn.Txn.Then(ops...)
	return txn
}

func (txn *slowDeleteTxn) Else(ops ...clientv3.Op) clientv3.Txn {
	txn.Txn = txn.Txn.Else(ops...)
	return txn
}

func (txn *slowDeleteTxn) Commit() (*clientv3.TxnResponse, error) {
	if txn.del && txn.kv.held.CompareAndSwap(false, true) {
		close(txn.kv.waiting)
		<-txn.kv.release
	}
	return txn.Txn.Commit()
}

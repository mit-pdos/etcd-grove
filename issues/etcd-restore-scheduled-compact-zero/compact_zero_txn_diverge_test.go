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

// Copy into server/etcdserver/txn (as zz_compact_zero_txn_diverge_test.go) and run
// `go test ./etcdserver/txn -run TestCompactZeroCrashDataDiverges` from server/.
// Fails at etcd-io/etcd@4b0b745025716b893c64dbee443e3f969931a16b; passes with fix.patch.

package txn

import (
	"context"
	"testing"

	"github.com/stretchr/testify/require"
	"go.uber.org/zap/zaptest"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/pkg/v3/traceutil"
	"go.etcd.io/etcd/server/v3/lease"
	betesting "go.etcd.io/etcd/server/v3/storage/backend/testing"
	"go.etcd.io/etcd/server/v3/storage/mvcc"
)

// rangeOldThenPut is a Txn entry: Range `a` at revision rev, then Put `c`.
func rangeOldThenPut(rev int64) *pb.TxnRequest {
	return &pb.TxnRequest{Success: []*pb.RequestOp{
		{Request: &pb.RequestOp_RequestRange{RequestRange: &pb.RangeRequest{Key: []byte("a"), Revision: rev}}},
		{Request: &pb.RequestOp_RequestPut{RequestPut: &pb.PutRequest{Key: []byte("c"), Value: []byte("v")}}},
	}}
}

func hasC(t *testing.T, s mvcc.KV) bool {
	r, err := s.Range(context.Background(), []byte("c"), nil, mvcc.RangeOptions{})
	require.NoError(t, err)
	return len(r.KVs) == 1
}

// Compact(0), then a crash before the finished record is committed (issues/etcd-restore-scheduled-compact-zero):
// the restarted member restores compact revision -1, the others keep 0, and a Txn whose Range has revision -1
// (accepted by the API: checkRangeRequest checks no revision) writes on the restarted member only.
func TestCompactZeroCrashDataDiverges(t *testing.T) {
	lg := zaptest.NewLogger(t)
	// Member A: applied Compact(0) and finished it.
	bA, _ := betesting.NewDefaultTmpBackend(t)
	t.Cleanup(func() { betesting.Close(t, bA) })
	sA := mvcc.NewStore(lg, bA, &lease.FakeLessor{}, mvcc.StoreConfig{})
	t.Cleanup(func() { sA.Close() })
	sA.Put([]byte("a"), []byte("1"), lease.NoLease)
	ch, err := sA.Compact(traceutil.TODO(), 0)
	require.NoError(t, err)
	<-ch

	// Member B: the same entries; its durable state is the one a crash after updateCompactRev's ForceCommit
	// (kvstore.go:213-216) and before the job's finished record is committed leaves: scheduled 0, no finished
	// record. Built by hand here; the e2e test of the issue reaches it with a crash.
	bB, _ := betesting.NewDefaultTmpBackend(t)
	t.Cleanup(func() { betesting.Close(t, bB) })
	s0 := mvcc.NewStore(lg, bB, &lease.FakeLessor{}, mvcc.StoreConfig{})
	s0.Put([]byte("a"), []byte("1"), lease.NoLease)
	tx := bB.BatchTx()
	tx.LockOutsideApply()
	mvcc.UnsafeSetScheduledCompact(tx, 0)
	tx.Unlock()
	bB.ForceCommit()
	s0.Close()
	sB := mvcc.NewStore(lg, bB, &lease.FakeLessor{}, mvcc.StoreConfig{}) // restart: restore
	t.Cleanup(func() { sB.Close() })

	_, _, errA := Txn(context.Background(), lg, rangeOldThenPut(-1), false, sA, &lease.FakeLessor{}, false)
	_, _, errB := Txn(context.Background(), lg, rangeOldThenPut(-1), false, sB, &lease.FakeLessor{}, false)
	t.Logf("member A: err=%v, c written=%v; restarted member B: err=%v, c written=%v", errA, hasC(t, sA), errB, hasC(t, sB))
	require.Equal(t, hasC(t, sA), hasC(t, sB), "the members' data should not diverge")
}

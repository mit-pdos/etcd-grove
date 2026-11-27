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

package mvcc

import (
	"fmt"
	"testing"
	"time"

	"go.uber.org/zap"

	"go.etcd.io/etcd/pkg/v3/traceutil"
	"go.etcd.io/etcd/server/v3/lease"
	betesting "go.etcd.io/etcd/server/v3/storage/backend/testing"
)

// compactionLeakStore builds a store whose compaction at the returned revision deletes one
// revision ("a"@2) and then keeps n revisions (n distinct keys written at revision 3): with
// CompactionBatchLimit 1, the job commits its one delete and sleeps, while its reader goroutine
// is still walking the n kept revisions, each through s.b.ReadTx().
func compactionLeakStore(t *testing.T, n int) (*store, func(), int64) {
	b, _ := betesting.NewDefaultTmpBackend(t)
	s := NewStore(zap.NewNop(), b, &lease.FakeLessor{}, StoreConfig{
		CompactionBatchLimit:    1,
		CompactionSleepInterval: time.Hour,
	})
	s.Put([]byte("a"), []byte("v"), lease.NoLease) // rev 2, compacted away
	txn := s.Write(traceutil.TODO())
	txn.Put([]byte("a"), []byte("v"), lease.NoLease)
	for i := 0; i < n; i++ {
		txn.Put([]byte(fmt.Sprintf("k%08d", i)), []byte("v"), lease.NoLease)
	}
	txn.End() // rev 3
	return s, func() { b.Close() }, 3
}

// TestScheduleCompactionReaderOutlivesRestore: Restore stops the running compaction job and then
// writes s.b; the job's reader goroutine, which the job left running, keeps reading s.b with no
// synchronization. Run with -race: a data race on store.b (the old code had no goroutine).
func TestScheduleCompactionReaderOutlivesRestore(t *testing.T) {
	s, closeB, rev := compactionLeakStore(t, 200000)
	defer closeB()
	if _, err := s.Compact(traceutil.TODO(), rev); err != nil {
		t.Fatal(err)
	}
	time.Sleep(100 * time.Millisecond) // the job is in its CompactionSleepInterval
	b2, _ := betesting.NewDefaultTmpBackend(t)
	defer b2.Close()
	if err := s.Restore(b2); err != nil { // closes stopc: the job returns; writes s.b
		t.Fatal(err)
	}
	time.Sleep(2 * time.Second) // the leaked reader still runs over s.b
	s.Close()
}

// TestScheduleCompactionReaderOutlivesClose: the server closes the store, then its backend
// (EtcdServer's stop: kv.Close, then be.Close). The job returns on the stop signal, but its reader
// goroutine keeps calling s.b.ReadTx().UnsafeRange on the closed backend: bbolt panics
// ("tx closed"), crashing the process.
func TestScheduleCompactionReaderOutlivesClose(t *testing.T) {
	s, closeB, rev := compactionLeakStore(t, 200000)
	if _, err := s.Compact(traceutil.TODO(), rev); err != nil {
		t.Fatal(err)
	}
	time.Sleep(100 * time.Millisecond) // the job is in its CompactionSleepInterval
	s.Close()                          // the job returns "interrupted due to stop signal"
	closeB()
	time.Sleep(2 * time.Second) // the leaked reader still runs: it panics on the closed tx
}

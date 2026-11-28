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
	"testing"
	"time"

	"go.uber.org/zap/zaptest"

	"go.etcd.io/etcd/pkg/v3/traceutil"
	"go.etcd.io/etcd/server/v3/lease"
	betesting "go.etcd.io/etcd/server/v3/storage/backend/testing"
)

// An unsynced watcher whose key changes only after more than syncWatchers' scan limit of
// other entries must still get that change: syncWatchers must not move it to the synced group
// (minRev = curRev+1) on a truncated scan that did not reach its event.
func testUnsyncedWatcherPastScanLimit(t *testing.T, batchMaxRevs, others, perTxn int) {
	b, _ := betesting.NewDefaultTmpBackend(t)
	s := New(zaptest.NewLogger(t), b, &lease.FakeLessor{}, StoreConfig{})
	oldMaxRevs := watchBatchMaxRevs
	defer func() {
		watchBatchMaxRevs = oldMaxRevs
		cleanup(s, b)
	}()
	watchBatchMaxRevs = batchMaxRevs

	other, key := []byte("a"), []byte("b")
	for done := 0; done < others; {
		txn := s.Write(traceutil.TODO())
		for j := 0; j < perTxn && done < others; j++ {
			txn.Put(other, other, lease.NoLease)
			done++
		}
		txn.End()
	}
	s.Put(key, key, lease.NoLease)
	wantRev := s.Rev()

	w := s.NewWatchStream()
	defer w.Close()
	// From revision 1: the watcher starts unsynced, behind every write above.
	w.Watch(t.Context(), 0, key, nil, 1)

	timeout := time.After(10 * time.Second)
	for {
		select {
		case resp := <-w.Chan():
			for _, e := range resp.Events {
				if string(e.Kv.Key) == string(key) && e.Kv.ModRevision == wantRev {
					return
				}
			}
		case <-timeout:
			t.Fatalf("watcher on %q from revision 1 never got the put at revision %d "+
				"(behind %d entries of another key)", key, wantRev, others)
		}
	}
}

// Scan limit watchBatchMaxRevs*maxWatchersPerSync*2 = 1*512*2 = 1024 entries.
func TestSyncWatchersScanLimitSkipsEvents(t *testing.T) {
	testUnsyncedWatcherPastScanLimit(t, 1, 1100, 1)
}

// The defaults: scan limit 1000*512*2 = 1,024,000 entries, passed in few large transactions.
func TestSyncWatchersScanLimitSkipsEventsDefaults(t *testing.T) {
	if testing.Short() {
		t.Skip("writes over a million entries")
	}
	testUnsyncedWatcherPastScanLimit(t, watchBatchMaxRevs, 1_030_000, 10_000)
}

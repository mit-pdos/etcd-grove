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

	"go.etcd.io/etcd/server/v3/lease"
	betesting "go.etcd.io/etcd/server/v3/storage/backend/testing"
)

// An unsynced watcher must receive every event of its key from its start revision on, however
// many revisions of other keys lie in between. With syncWatchers' scan bounded to
// [minRev, minRev+watchBatchMaxRevs+1), a watcher whose key has no event in that window is moved
// to synced at curRev+1, and one with fewer than watchBatchMaxRevs revisions of events in it is
// too: the events of its key past the window are never sent.
func TestSyncWatchersNoEventLossBeyondWindow(t *testing.T) {
	tcs := []struct {
		name     string
		putsAt   []int // indexes (among the n puts) that write the watched key
		wantRevs []int64
	}{
		// rev 2..2001 are puts of "other", rev 2002 the put of "watched".
		{name: "no event in the first window", putsAt: []int{2000}, wantRevs: []int64{2002}},
		// rev 2 is "watched", 3..2001 "other", 2002 "watched".
		{name: "one event in the window, one past it", putsAt: []int{0, 2000}, wantRevs: []int64{2, 2002}},
	}
	for _, tc := range tcs {
		t.Run(tc.name, func(t *testing.T) {
			b, _ := betesting.NewDefaultTmpBackend(t)
			s := New(zaptest.NewLogger(t), b, &lease.FakeLessor{}, StoreConfig{})
			defer cleanup(s, b)

			watched, other, v := []byte("watched"), []byte("other"), []byte("v")
			isWatched := map[int]bool{}
			for _, i := range tc.putsAt {
				isWatched[i] = true
			}
			for i := 0; i <= 2000; i++ {
				if isWatched[i] {
					s.Put(watched, v, lease.NoLease)
				} else {
					s.Put(other, v, lease.NoLease)
				}
			}

			w := s.NewWatchStream()
			defer w.Close()
			// From revision 1: the watcher starts unsynced, 2001 revisions behind.
			if _, err := w.Watch(t.Context(), 0, watched, nil, 1); err != nil {
				t.Fatal(err)
			}

			var got []int64
			timeout := time.After(5 * time.Second)
			for len(got) < len(tc.wantRevs) {
				select {
				case resp := <-w.Chan():
					for _, ev := range resp.Events {
						got = append(got, ev.Kv.ModRevision)
					}
				case <-timeout:
					t.Fatalf("events of %q at revisions %v, want %v (lost)", watched, got, tc.wantRevs)
				}
			}
			for i := range tc.wantRevs {
				if got[i] != tc.wantRevs[i] {
					t.Fatalf("events at revisions %v, want %v", got, tc.wantRevs)
				}
			}
		})
	}
}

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
	"context"
	"sync"
	"testing"

	"go.uber.org/zap"
	"go.uber.org/zap/zapcore"
	"go.uber.org/zap/zaptest"

	"go.etcd.io/etcd/pkg/v3/traceutil"
	"go.etcd.io/etcd/server/v3/lease"
	betesting "go.etcd.io/etcd/server/v3/storage/backend/testing"
)

// TestPR18184CompactKeepsLatestRevision: a key written before the compaction revision and
// not since must still be readable after the compaction. With etcd-io/etcd#18184,
// treeIndex.Compact returns an empty keep set, so scheduleCompaction deletes the key's latest
// revision from the backend while the index still points at it; the next Range reaches
// rangeKeys' lg.Fatal("range failed to find revision pair").
func TestPR18184CompactKeepsLatestRevision(t *testing.T) {
	b, _ := betesting.NewDefaultTmpBackend(t)
	defer betesting.Close(t, b)
	lg := zaptest.NewLogger(t, zaptest.WrapOptions(zap.WithFatalHook(zapcore.WriteThenPanic)))
	s := NewStore(lg, b, &lease.FakeLessor{}, StoreConfig{})
	defer s.Close()

	s.Put([]byte("foo"), []byte("v1"), lease.NoLease) // rev 2
	s.Put([]byte("bar"), []byte("v2"), lease.NoLease) // rev 3

	done, err := s.Compact(traceutil.TODO(), 3)
	if err != nil {
		t.Fatal(err)
	}
	<-done

	defer func() {
		if r := recover(); r != nil {
			t.Fatalf("Range of foo after Compact(3) panicked: %v", r)
		}
	}()
	r, err := s.Range(context.TODO(), []byte("foo"), nil, RangeOptions{})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.KVs) != 1 || string(r.KVs[0].Value) != "v1" {
		t.Fatalf("Range of foo after Compact(3) = %v, want v1", r.KVs)
	}
}

// TestPR18184ConcurrentReadWrite: reads concurrent with writes, as etcd's apply loop and its
// serializable reads do. #18184 removes treeIndex's lock: run with -race.
func TestPR18184ConcurrentReadWrite(t *testing.T) {
	b, _ := betesting.NewDefaultTmpBackend(t)
	defer betesting.Close(t, b)
	s := NewStore(zaptest.NewLogger(t), b, &lease.FakeLessor{}, StoreConfig{})
	defer s.Close()

	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		for i := 0; i < 1000; i++ {
			s.Range(context.TODO(), []byte("a"), []byte("z"), RangeOptions{})
		}
	}()
	for i := 0; i < 1000; i++ {
		s.Put([]byte("foo"), []byte("v"), lease.NoLease)
	}
	wg.Wait()
}

// TestPR18184RestoreAfterDelete: a store whose backend holds a deleted key must reopen.
// #18184's restoreIntoIndex indexes the backend's revision keys (rkv.key) instead of the user
// keys, so the tombstone's key (the revision key with its mark) is not found and it panics("a").
func TestPR18184RestoreAfterDelete(t *testing.T) {
	b, _ := betesting.NewDefaultTmpBackend(t)
	defer betesting.Close(t, b)
	s := NewStore(zaptest.NewLogger(t), b, &lease.FakeLessor{}, StoreConfig{})
	s.Put([]byte("foo"), []byte("v1"), lease.NoLease)
	s.DeleteRange([]byte("foo"), nil)
	s.Commit()

	defer func() {
		if r := recover(); r != nil {
			t.Fatalf("restore panicked: %v", r)
		}
	}()
	if err := s.Restore(b); err != nil {
		t.Fatal(err)
	}
	s.Put([]byte("bar"), []byte("v2"), lease.NoLease)
	r, err := s.Range(context.TODO(), []byte("bar"), nil, RangeOptions{})
	if err != nil || len(r.KVs) != 1 {
		t.Fatalf("Range of bar after restore = %v, %v", r, err)
	}
}

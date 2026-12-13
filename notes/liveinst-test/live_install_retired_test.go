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

package storage

import (
	"fmt"
	"os"
	"path/filepath"
	"testing"
	"time"

	"go.uber.org/zap/zaptest"

	"go.etcd.io/etcd/server/v3/config"
	"go.etcd.io/etcd/server/v3/etcdserver/api/snap"
	"go.etcd.io/etcd/server/v3/etcdserver/cindex"
	"go.etcd.io/etcd/server/v3/storage/backend"
	"go.etcd.io/etcd/server/v3/storage/schema"
	"go.etcd.io/raft/v3/raftpb"
)

func put(t *testing.T, be backend.Backend, k, v string) {
	t.Helper()
	tx := be.BatchTx()
	tx.Lock()
	tx.UnsafeCreateBucket(schema.Key)
	tx.UnsafePut(schema.Key, []byte(k), []byte(v))
	tx.Unlock()
	be.ForceCommit()
}

func get(be backend.Backend, k string) string {
	rtx := be.ReadTx()
	rtx.RLock()
	defer rtx.RUnlock()
	_, vs := rtx.UnsafeRange(schema.Key, []byte(k), nil, 0)
	if len(vs) == 0 {
		return ""
	}
	return string(vs[0])
}

// TestLiveInstallRetiredBackendMissesDB follows applySnapshot's data side
// (server/etcdserver/server.go: OpenSnapshotBackend, consistIndex.SetBackend,
// then `go oldbe.Close()`) with the hooks the server shares between the two
// backends. The old backend keeps committing after the rename: before
// SetBackend at the old index, after it at the new index (its closing
// commit's OnPreCommitUnsafe), onto its old contents. Those commits land on
// the inode the rename unlinked: `db` holds the snapshot's data and index
// only. A hard link taken before the rename shows what the old inode got.
func TestLiveInstallRetiredBackendMissesDB(t *testing.T) {
	lg := zaptest.NewLogger(t)
	dir := t.TempDir()
	cfg := config.ServerConfig{Logger: lg, DataDir: dir}
	if err := os.MkdirAll(cfg.SnapDir(), 0o700); err != nil {
		t.Fatal(err)
	}
	ss := snap.New(lg, cfg.SnapDir())

	ci := cindex.NewConsistentIndex(nil)
	hooks := NewBackendHooks(lg, ci)
	oldbe := OpenBackend(cfg, hooks)
	ci.SetBackend(oldbe)
	schema.CreateMetaBucket(oldbe.BatchTx())
	ci.SetConsistentIndex(5, 1)
	put(t, oldbe, "k", "old")

	// The received image at index 10 (what the transport saves).
	const j = 10
	snapPath := filepath.Join(cfg.SnapDir(), "000000000000000a.snap.db")
	sbe := backend.NewDefaultBackend(lg, snapPath)
	tx := sbe.BatchTx()
	tx.Lock()
	schema.UnsafeCreateMetaBucket(tx)
	schema.UnsafeUpdateConsistentIndex(tx, j, 2)
	tx.Unlock()
	put(t, sbe, "k", "new")
	if err := sbe.Close(); err != nil {
		t.Fatal(err)
	}

	keep := filepath.Join(dir, "old.keep")
	if err := os.Link(cfg.BackendPath(), keep); err != nil {
		t.Fatal(err)
	}

	sn := &raftpb.Snapshot{Metadata: &raftpb.SnapshotMetadata{Index: new(uint64(j)), Term: new(uint64(2))}}
	newbe, err := OpenSnapshotBackend(cfg, ss, sn, hooks)
	if err != nil {
		t.Fatal(err)
	}
	// Before SetBackend: an old-backend commit (the batch timer's) at the old index.
	put(t, oldbe, "late1", "x")
	ci.SetBackend(newbe)
	if got := ci.ConsistentIndex(); got != j {
		t.Fatalf("consistent index after SetBackend = %d, want %d", got, j)
	}
	// After SetBackend: the old backend's last commits carry the new index.
	put(t, oldbe, "late2", "x")
	if err := oldbe.Close(); err != nil {
		t.Fatal(err)
	}
	put(t, newbe, "k2", "after")
	if err := newbe.Close(); err != nil {
		t.Fatal(err)
	}

	// `db`: the image and the new backend's commits, nothing of the old backend's.
	be := backend.NewDefaultBackend(lg, cfg.BackendPath())
	if v := get(be, "k"); v != "new" {
		t.Errorf("db: k = %q, want \"new\"", v)
	}
	if v := get(be, "late1") + get(be, "late2"); v != "" {
		t.Errorf("db holds the retired backend's commits: %q", v)
	}
	if i, _ := schema.ReadConsistentIndex(be.ReadTx()); i != j {
		t.Errorf("db: consistent index = %d, want %d", i, j)
	}
	be.Close()

	// The unlinked old inode: old contents under the new index (not an image).
	ob := backend.NewDefaultBackend(lg, keep)
	defer ob.Close()
	if v := get(ob, "k"); v != "old" {
		t.Errorf("old inode: k = %q, want \"old\"", v)
	}
	if get(ob, "late2") != "x" {
		t.Errorf("old inode: late2 missing")
	}
	i, _ := schema.ReadConsistentIndex(ob.ReadTx())
	t.Logf("old inode after Close: k=%q, consistent index %d (the new image's is %d)", get(ob, "k"), i, j)
	if i != j {
		t.Errorf("old inode: consistent index = %d, want %d (the closing commit's)", i, j)
	}
}

func saveImage(t *testing.T, cfg config.ServerConfig, j uint64, v string) {
	t.Helper()
	p := filepath.Join(cfg.SnapDir(), fmt.Sprintf("%016x.snap.db", j))
	sbe := backend.NewDefaultBackend(cfg.Logger, p)
	tx := sbe.BatchTx()
	tx.Lock()
	schema.UnsafeCreateMetaBucket(tx)
	schema.UnsafeUpdateConsistentIndex(tx, j, 2)
	tx.Unlock()
	put(t, sbe, "k", v)
	if err := sbe.Close(); err != nil {
		t.Fatal(err)
	}
}

// TestLiveInstallTwoRetiredOverlap: the next live install can start while the
// previous one's `go oldbe.Close()` is still blocked (Close waits for the old
// backend's open read transactions, backend.go:484-489). Two retired backends
// then coexist, each still able to commit; `db` holds the last image only.
func TestLiveInstallTwoRetiredOverlap(t *testing.T) {
	lg := zaptest.NewLogger(t)
	dir := t.TempDir()
	cfg := config.ServerConfig{Logger: lg, DataDir: dir}
	if err := os.MkdirAll(cfg.SnapDir(), 0o700); err != nil {
		t.Fatal(err)
	}
	ss := snap.New(lg, cfg.SnapDir())
	ci := cindex.NewConsistentIndex(nil)
	hooks := NewBackendHooks(lg, ci)
	be0 := OpenBackend(cfg, hooks)
	ci.SetBackend(be0)
	schema.CreateMetaBucket(be0.BatchTx())
	ci.SetConsistentIndex(5, 1)
	put(t, be0, "k", "v0")

	install := func(old backend.Backend, j uint64, v string) (backend.Backend, chan error) {
		saveImage(t, cfg, j, v)
		sn := &raftpb.Snapshot{Metadata: &raftpb.SnapshotMetadata{Index: new(j), Term: new(uint64(2))}}
		nb, err := OpenSnapshotBackend(cfg, ss, sn, hooks)
		if err != nil {
			t.Fatal(err)
		}
		ci.SetBackend(nb)
		if got := ci.ConsistentIndex(); got != j {
			t.Fatalf("index after SetBackend = %d, want %d", got, j)
		}
		done := make(chan error, 1)
		go func() { done <- old.Close() }()
		return nb, done
	}

	// A reader on be0 (a range in flight) keeps be0's Close from returning.
	rtx := be0.ConcurrentReadTx()
	rtx.RLock()
	be1, done0 := install(be0, 10, "v1")
	select {
	case <-done0:
		t.Fatal("be0's Close returned while its reader was open")
	case <-time.After(300 * time.Millisecond):
	}
	put(t, be1, "late1", "x") // be1 current, then retired by the next install
	be2, done1 := install(be1, 20, "v2")
	if err := <-done1; err != nil { // be1's Close: no reader
		t.Fatal(err)
	}
	select {
	case <-done0:
		t.Fatal("be0's Close returned while its reader was open")
	default:
	}
	rtx.RUnlock() // the reader finishes: be0's Close returns
	if err := <-done0; err != nil {
		t.Fatal(err)
	}
	put(t, be2, "k2", "after")
	if err := be2.Close(); err != nil {
		t.Fatal(err)
	}
	be := backend.NewDefaultBackend(lg, cfg.BackendPath())
	defer be.Close()
	if v := get(be, "k"); v != "v2" {
		t.Errorf("db: k = %q, want \"v2\"", v)
	}
	if get(be, "late1") != "" {
		t.Errorf("db holds a retired backend's commit")
	}
	if i, _ := schema.ReadConsistentIndex(be.ReadTx()); i != 20 {
		t.Errorf("db: consistent index = %d, want 20", i)
	}
}

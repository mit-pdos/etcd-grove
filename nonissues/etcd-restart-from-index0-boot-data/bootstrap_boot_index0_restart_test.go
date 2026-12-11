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

package etcdserver

import (
	"context"
	"fmt"
	"path/filepath"
	"sort"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	bolt "go.etcd.io/bbolt"
	"go.uber.org/zap/zaptest"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/server/v3/storage/backend"
	"go.etcd.io/etcd/server/v3/storage/schema"
	"go.etcd.io/etcd/server/v3/storage/wal"
	"go.etcd.io/raft/v3/raftpb"
)

// holdAfterFirstSave lets the raft loop's first Save (the bootstrap Ready's: the conf entries and
// the first HardState, synced) complete, then holds the raft loop until released, so that the WAL
// on disk does not move while the test copies it.
type holdAfterFirstSave struct {
	holdFirstSave
}

func (h *holdAfterFirstSave) Save(st *raftpb.HardState, ents []*raftpb.Entry) error {
	err := h.Storage.Save(st, ents)
	if !h.first {
		h.first = true
		close(h.entered)
		<-h.release
	}
	return err
}

// dbContent lists, read straight from the bbolt file, each bucket with its number of keys, and
// the keys of the meta bucket.
type dbContent struct {
	buckets  map[string]int
	metaKeys []string
}

func readDB(t *testing.T, path string) dbContent {
	db, err := bolt.Open(path, 0o600, &bolt.Options{ReadOnly: true})
	require.NoError(t, err)
	defer db.Close()
	c := dbContent{buckets: map[string]int{}}
	require.NoError(t, db.View(func(tx *bolt.Tx) error {
		return tx.ForEach(func(name []byte, b *bolt.Bucket) error {
			n := 0
			require.NoError(t, b.ForEach(func(k, _ []byte) error {
				n++
				if string(name) == "meta" {
					c.metaKeys = append(c.metaKeys, string(k))
				}
				return nil
			}))
			c.buckets[string(name)] = n
			return nil
		})
	}))
	sort.Strings(c.metaKeys)
	return c
}

func (c dbContent) String() string {
	names := make([]string, 0, len(c.buckets))
	for n := range c.buckets {
		names = append(names, n)
	}
	sort.Strings(names)
	s := ""
	for _, n := range names {
		s += fmt.Sprintf("%s(%d) ", n, c.buckets[n])
	}
	return fmt.Sprintf("buckets: %smeta keys: %v", s, c.metaKeys)
}

// trimDB deletes every bucket of the db but keep, as a crash would leave a backend in which only
// the first of NewServer's bucket creations were committed.
func trimDB(t *testing.T, path string, keep ...string) {
	db, err := bolt.Open(path, 0o600, nil)
	require.NoError(t, err)
	defer db.Close()
	kept := map[string]bool{}
	for _, k := range keep {
		kept[k] = true
	}
	require.NoError(t, db.Update(func(tx *bolt.Tx) error {
		var drop [][]byte
		require.NoError(t, tx.ForEach(func(name []byte, _ *bolt.Bucket) error {
			if !kept[string(name)] {
				drop = append(drop, append([]byte(nil), name...))
			}
			return nil
		}))
		for _, n := range drop {
			if err := tx.DeleteBucket(n); err != nil {
				return err
			}
		}
		return nil
	}))
}

func dbIndex(t *testing.T, path string) (ci, term uint64) {
	be := backend.NewDefaultBackend(zaptest.NewLogger(t), path)
	defer be.Close()
	return schema.ReadConsistentIndex(be.ReadTx())
}

// F12's T1 route (A) (etcd-grove, #84 7578428121, step 1): the first Save is synced while the backend
// still holds only NewServer's own commits, at consistent index 0 (the conf apply waits for the batch
// timer, held off here). A crash then leaves a saved WAL beside index-0 boot data, and the next start
// takes the restart branch: consistent index 0, every WAL entry replayed, every bucket re-created by
// its CreateBucketIfNotExists. Checked for the db as the crash left it and for that db trimmed to
// meta and members, and to meta alone.
func TestRestartFromIndex0BootData(t *testing.T) {
	t.Cleanup(serverFeatureEnabled.Reset)
	dir := t.TempDir()
	cfg := unsavedAppliedCfg(t, dir)
	// No backend commit but NewServer's own ForceCommits: the batch timer and limit never fire.
	cfg.BackendBatchInterval = time.Hour
	cfg.BackendBatchLimit = 1 << 30
	srv, err := NewServer(cfg)
	require.NoError(t, err)
	hold := &holdAfterFirstSave{holdFirstSave{Storage: srv.r.storage, entered: make(chan struct{}), release: make(chan struct{})}}
	srv.r.storage = hold
	srv.Start()

	select {
	case <-hold.entered:
	case <-time.After(10 * time.Second):
		t.Fatal("no first Save")
	}
	// The crash: the disk holds the synced first Save and the backend's committed data.
	crashDir := t.TempDir()
	copyTree(t, dir, crashDir)
	close(hold.release)
	control := observe(t, srv)
	srv.HardStop()

	unsaved, err := wal.Unsaved(cfg.Logger, filepath.Join(crashDir, "member", "wal"))
	require.NoError(t, err)
	require.False(t, unsaved, "the crash image's WAL holds the synced first Save")
	dbPath := filepath.Join(crashDir, "member", "snap", "db")
	crashDB := readDB(t, dbPath)
	t.Logf("crash image db: %v", crashDB)
	ci, term := dbIndex(t, dbPath)
	t.Logf("crash image db: consistent index %d, term %d", ci, term)
	require.Equal(t, uint64(0), ci, "the crash image's backend is at index 0")

	images := map[string][]string{"asis": nil, "meta+members": {"meta", "members"}, "meta": {"meta"}}
	for _, name := range []string{"asis", "meta+members", "meta"} {
		t.Run(name, func(t *testing.T) {
			img := t.TempDir()
			copyTree(t, crashDir, img)
			p := filepath.Join(img, "member", "snap", "db")
			if keep := images[name]; keep != nil {
				trimDB(t, p, keep...)
			}
			before := readDB(t, p)
			t.Logf("%s image db: %v", name, before)
			ci, _ := dbIndex(t, p)
			require.Equal(t, uint64(0), ci)

			srv2, err := NewServer(unsavedAppliedCfg(t, img))
			require.NoError(t, err, "restart from a saved WAL beside index-0 boot data")
			// The restart branch: raft's storage holds the WAL's HardState and entries (a fresh start
			// leaves it empty and hands raft the bootstrap peers instead).
			hs, _, err := srv2.r.raftStorage.InitialState()
			require.NoError(t, err)
			li, err := srv2.r.raftStorage.LastIndex()
			require.NoError(t, err)
			t.Logf("%s restart: WAL HardState %v, last index %d", name, hs, li)
			require.GreaterOrEqual(t, hs.GetTerm(), uint64(1), "restart branch: the WAL's HardState")
			require.GreaterOrEqual(t, li, uint64(1), "restart branch: the WAL's entries")

			srv2.Start()
			restarted := observe(t, srv2)
			ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
			rr, err := srv2.Range(ctx, &pb.RangeRequest{Key: []byte("k"), RangeEnd: []byte("l")})
			cancel()
			require.NoError(t, err)
			require.Len(t, rr.Kvs, 30, "the restarted member serves a range over its puts")
			srv2.HardStop()

			after := readDB(t, p)
			ci2, term2 := dbIndex(t, p)
			t.Logf("%s restarted db: %v; consistent index %d, term %d", name, after, ci2, term2)
			for b := range crashDB.buckets {
				assert.Contains(t, after.buckets, b, "bucket re-created on restart")
			}
			assert.GreaterOrEqual(t, ci2, uint64(1))

			t.Logf("control:   %+v", control)
			t.Logf("restarted: %+v", restarted)
			assert.Equal(t, control.members, restarted.members, "membership")
			assert.Equal(t, control.raftVoters, restarted.raftVoters, "raft's configuration")
			assert.Equal(t, control.backendCS, restarted.backendCS, "the backend's ConfState")
			assert.Equal(t, control.snapshotCS, restarted.snapshotCS, "the raft snapshot's ConfState")
		})
	}
}

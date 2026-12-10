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

// Helpers of the fork's bootstrap_unsaved_applied_test.go, bootstrap_boot_index0_restart_test.go
// and bootstrap_boot_interior_restart_test.go (etcd-grove nonissues/), copied unchanged for a run
// at upstream etcd-io/etcd@f061acd09.

import (
	"fmt"
	"io"
	"os"
	"path/filepath"
	"sort"
	"sync"
	"testing"

	"github.com/stretchr/testify/require"
	bolt "go.etcd.io/bbolt"
	"go.uber.org/zap/zaptest"

	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/etcdserver/api/membership"
	"go.etcd.io/etcd/server/v3/etcdserver/cindex"
	serverstorage "go.etcd.io/etcd/server/v3/storage"
	"go.etcd.io/etcd/server/v3/storage/backend"
	"go.etcd.io/etcd/server/v3/storage/schema"
	"go.etcd.io/raft/v3/raftpb"
)

// holdFirstSave holds the raft loop's first Save (the bootstrap Ready's) until released: the
// state a crash before that Save reached the disk leaves.
type holdFirstSave struct {
	serverstorage.Storage
	entered chan struct{}
	release chan struct{}
	first   bool
}

func (h *holdFirstSave) Save(st *raftpb.HardState, ents []*raftpb.Entry) error {
	if !h.first {
		h.first = true
		close(h.entered)
		<-h.release
	}
	return h.Storage.Save(st, ents)
}

func copyTree(t *testing.T, src, dst string) {
	require.NoError(t, filepath.Walk(src, func(p string, info os.FileInfo, err error) error {
		if err != nil {
			return err
		}
		rel, err := filepath.Rel(src, p)
		if err != nil {
			return err
		}
		target := filepath.Join(dst, rel)
		if info.IsDir() {
			return os.MkdirAll(target, info.Mode().Perm())
		}
		in, err := os.Open(p)
		if err != nil {
			return err
		}
		defer in.Close()
		out, err := os.OpenFile(target, os.O_CREATE|os.O_WRONLY|os.O_TRUNC, info.Mode().Perm())
		if err != nil {
			return err
		}
		defer out.Close()
		_, err = io.Copy(out, in)
		return err
	}))
}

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

func dbIndex(t *testing.T, path string) (ci, term uint64) {
	be := backend.NewDefaultBackend(zaptest.NewLogger(t), path)
	defer be.Close()
	return schema.ReadConsistentIndex(be.ReadTx())
}


// commitBeforeApplying commits the backend just before the apply thread starts applying entry
// `at` (the backend's batch timer firing between two applies), then holds the apply thread until
// released, so that the backend on disk holds exactly the applies of the entries before `at`.
type commitBeforeApplying struct {
	cindex.ConsistentIndexer
	at      uint64
	commit  func()
	entered chan struct{}
	release chan struct{}
	once    sync.Once
}

func (c *commitBeforeApplying) SetConsistentApplyingIndex(v uint64, term uint64) {
	if v == c.at {
		c.once.Do(func() {
			c.commit()
			close(c.entered)
			<-c.release
		})
	}
	c.ConsistentIndexer.SetConsistentApplyingIndex(v, term)
}

func memberIDs(ms []*membership.Member) []types.ID {
	var ids []types.ID
	for _, m := range ms {
		ids = append(ids, m.ID)
	}
	sort.Slice(ids, func(i, j int) bool { return ids[i] < ids[j] })
	return ids
}

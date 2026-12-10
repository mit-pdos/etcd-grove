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
	"path/filepath"
	"sort"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	bolt "go.etcd.io/bbolt"

	serverstorage "go.etcd.io/etcd/server/v3/storage"
	"go.etcd.io/etcd/server/v3/storage/wal"
	"go.etcd.io/raft/v3/raftpb"
)

// dbOnDisk is what a crash image's backend file holds: its buckets (sorted) and its meta
// bucket's keys, read with bbolt directly from a copy of the data directory.
type dbOnDisk struct {
	buckets  []string
	metaKeys []string
	keys     map[string][]string // each bucket's keys but the mvcc key bucket's
}

func readDBOnDisk(t *testing.T, crashDir string) dbOnDisk {
	db, err := bolt.Open(filepath.Join(crashDir, "member", "snap", "db"), 0o600, &bolt.Options{ReadOnly: true})
	require.NoError(t, err)
	defer db.Close()
	d := dbOnDisk{keys: map[string][]string{}}
	require.NoError(t, db.View(func(tx *bolt.Tx) error {
		return tx.ForEach(func(name []byte, b *bolt.Bucket) error {
			d.buckets = append(d.buckets, string(name))
			if string(name) != "key" {
				d.keys[string(name)] = []string{}
				_ = b.ForEach(func(k, _ []byte) error {
					d.keys[string(name)] = append(d.keys[string(name)], string(k))
					return nil
				})
			}
			if string(name) == "meta" {
				return b.ForEach(func(k, _ []byte) error {
					d.metaKeys = append(d.metaKeys, string(k))
					return nil
				})
			}
			return nil
		})
	}))
	sort.Strings(d.buckets)
	sort.Strings(d.metaKeys)
	return d
}

func crashImage(t *testing.T, dir string) string {
	crashDir := t.TempDir()
	copyTree(t, dir, crashDir)
	return crashDir
}

// F12 audit (etcd-grove #92, hNSF): when NewServer returns at a first start, no Save has been
// written (raft runs only from Start), so the WAL is Create's. A crash then (the image copied
// before Start) leaves an unsaved WAL, and the next start bootstraps fresh. The backend on disk
// holds the constructors' buckets at consistent index 0 (no consistent_index key).
func TestF12AuditNewServerReturnRebootsFresh(t *testing.T) {
	t.Cleanup(serverFeatureEnabled.Reset)
	dir := t.TempDir()
	cfg := unsavedAppliedCfg(t, dir)
	srv, err := NewServer(cfg)
	require.NoError(t, err)

	crashDir := crashImage(t, dir)
	d := readDBOnDisk(t, crashDir)
	t.Logf("NewServer returned: buckets %v, keys %v", d.buckets, d.keys)
	assert.NotContains(t, d.metaKeys, "consistent_index", "a consistent index is committed before Start")
	unsaved, err := wal.Unsaved(cfg.Logger, filepath.Join(crashDir, "member", "wal"))
	require.NoError(t, err)
	require.True(t, unsaved, "the WAL holds a Save when NewServer returns")

	srv.Start()
	control := observe(t, srv)
	srv.HardStop()

	cfg2 := unsavedAppliedCfg(t, crashDir)
	srv2, err := NewServer(cfg2)
	require.NoError(t, err)
	srv2.Start()
	restarted := observe(t, srv2)
	srv2.HardStop()
	t.Logf("control:   %+v", control)
	t.Logf("restarted: %+v", restarted)
	assert.Equal(t, control.members, restarted.members)
	assert.Equal(t, control.raftVoters, restarted.raftVoters)
	assert.Equal(t, control.backendCS, restarted.backendCS)
}

// copyAfterFirstSave takes a crash image right after the first Save returned (synced), before the
// raft loop goes on.
type copyAfterFirstSave struct {
	serverstorage.Storage
	t        *testing.T
	dir      string
	crashDir string
	done     bool
}

func (c *copyAfterFirstSave) Save(st *raftpb.HardState, ents []*raftpb.Entry) error {
	err := c.Storage.Save(st, ents)
	if !c.done && err == nil && len(ents) > 0 {
		c.done = true
		c.crashDir = crashImage(c.t, c.dir)
	}
	return err
}

// F12 audit (etcd-grove #92, the mirror question): at the first synced Save (the member's birth),
// what the backend has committed on disk; and a crash there restarts (the WAL holds the Save)
// correctly.
func TestF12AuditBirthBackendOnDisk(t *testing.T) {
	t.Cleanup(serverFeatureEnabled.Reset)
	dir := t.TempDir()
	cfg := unsavedAppliedCfg(t, dir)
	srv, err := NewServer(cfg)
	require.NoError(t, err)
	c := &copyAfterFirstSave{Storage: srv.r.storage, t: t, dir: dir}
	srv.r.storage = c
	srv.Start()
	control := observe(t, srv)
	srv.HardStop()
	require.NotEmpty(t, c.crashDir, "no first Save")

	d := readDBOnDisk(t, c.crashDir)
	t.Logf("first Save synced: buckets %v, keys %v", d.buckets, d.keys)
	assert.NotContains(t, d.metaKeys, "consistent_index", "the backend committed index >= 1 before the first Save synced (this run)")
	unsaved, err := wal.Unsaved(cfg.Logger, filepath.Join(c.crashDir, "member", "wal"))
	require.NoError(t, err)
	require.False(t, unsaved, "the image's WAL lacks the synced Save")

	cfg2 := unsavedAppliedCfg(t, c.crashDir)
	srv2, err := NewServer(cfg2)
	require.NoError(t, err)
	srv2.Start()
	restarted := observe(t, srv2)
	srv2.HardStop()
	t.Logf("control:   %+v", control)
	t.Logf("restarted: %+v", restarted)
	assert.Equal(t, control.members, restarted.members)
	assert.Equal(t, control.raftVoters, restarted.raftVoters)
	assert.Equal(t, control.backendCS, restarted.backendCS)
}

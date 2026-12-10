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
	"bytes"
	"io/fs"
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/require"
	"go.uber.org/zap/zaptest"

	"go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/client/pkg/v3/fileutil"
	"go.etcd.io/etcd/pkg/v3/pbutil"
	"go.etcd.io/etcd/server/v3/config"
	"go.etcd.io/etcd/server/v3/etcdserver/api/snap"
	"go.etcd.io/etcd/server/v3/features"
	"go.etcd.io/etcd/server/v3/storage/backend"
	"go.etcd.io/etcd/server/v3/storage/schema"
	"go.etcd.io/etcd/server/v3/storage/wal"
	"go.etcd.io/etcd/server/v3/storage/wal/walpb"
	"go.etcd.io/raft/v3/raftpb"
)

var snapRenameMarker = backend.Bucket(schema.Key)

func snapRenameCfg(t *testing.T, dir string) config.ServerConfig {
	lg := zaptest.NewLogger(t)
	return config.ServerConfig{
		Name:              "m1",
		DataDir:           dir,
		Logger:            lg,
		ServerFeatureGate: features.NewDefaultServerFeatureGate("test", lg),
	}
}

// writeBackendAt writes a bbolt file at path with consistent index ci and a key "who" = tag.
func writeBackendAt(t *testing.T, cfg config.ServerConfig, path string, ci uint64, tag string) {
	be := backend.NewDefaultBackend(cfg.Logger, path)
	tx := be.BatchTx()
	tx.LockOutsideApply()
	schema.UnsafeCreateMetaBucket(tx)
	schema.UnsafeUpdateConsistentIndex(tx, ci, 1)
	tx.UnsafeCreateBucket(snapRenameMarker)
	tx.UnsafePut(snapRenameMarker, []byte("who"), []byte(tag))
	tx.Unlock()
	be.ForceCommit()
	require.NoError(t, be.Close())
}

func snapRenameCopyTree(t *testing.T, src, dst string) {
	require.NoError(t, filepath.WalkDir(src, func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		rel, _ := filepath.Rel(src, p)
		if d.IsDir() {
			return os.MkdirAll(filepath.Join(dst, rel), 0o700)
		}
		b, err := os.ReadFile(p)
		if err != nil {
			return err
		}
		return os.WriteFile(filepath.Join(dst, rel), b, 0o600)
	}))
}

// TestRestartCrashInSnapshotBackendRename: the crash window of OpenSnapshotBackend at a restart's
// recovery (bootstrap.go recoverSnapshot -> RecoverSnapshotBackend -> OpenSnapshotBackend), between
// os.Rename(<j>.snap.db, db) (backend.go:71) and the directory's fsync (backend.go:75).
//
// The disk before the call: a WAL whose newest valid snapshot record is j = 10, an old backend at
// consistent index 5, and the received <j>.snap.db at consistent index 10 (SaveDBFrom synced it
// and its directory before the WAL snapshot record was written). A crash in the window leaves one
// of two images (a rename is kept or lost whole by a crash: configuration C's journal-order
// assumption): (A) the rename lost: <j>.snap.db and the old db; (B) the rename kept: db is the
// snapshot's file, no <j>.snap.db. Image A is also what a crash anywhere between the boot's start
// and the rename leaves, and what a second crash in the same window at the next boot leaves.
//
// The next boot's bootstrapBackend must, from either image, come up on the snapshot's backend (the
// consistent index 10 and the snapshot's content) with no <j>.snap.db left.
func TestRestartCrashInSnapshotBackendRename(t *testing.T) {
	const j, iOld = uint64(10), uint64(5)
	base := t.TempDir()
	cfg := snapRenameCfg(t, base)
	require.NoError(t, os.MkdirAll(cfg.SnapDir(), 0o700))

	// the old backend at db
	writeBackendAt(t, cfg, cfg.BackendPath(), iOld, "old")
	// the received snapshot's database, saved as SaveDBFrom does (synced file and directory)
	tmp := filepath.Join(t.TempDir(), "snapdb")
	writeBackendAt(t, cfg, tmp, j, "snap")
	data, err := os.ReadFile(tmp)
	require.NoError(t, err)
	ss := snap.New(cfg.Logger, cfg.SnapDir())
	_, err = ss.SaveDBFrom(bytes.NewReader(data), j)
	require.NoError(t, err)
	snapPath := filepath.Join(cfg.SnapDir(), "000000000000000a.snap.db")
	require.True(t, fileutil.Exist(snapPath))

	// the WAL: snapshot record j, committed
	md := pbutil.MustMarshalMessage(&etcdserverpb.Metadata{NodeID: new(uint64(1)), ClusterID: new(uint64(0x1000))})
	w, err := wal.Create(cfg.Logger, cfg.WALDir(), md)
	require.NoError(t, err)
	require.NoError(t, w.SaveSnapshot(&walpb.Snapshot{Index: new(j), Term: new(uint64(1)),
		ConfState: &raftpb.ConfState{Voters: []uint64{1}}}))
	require.NoError(t, w.Save(&raftpb.HardState{Term: new(uint64(1)), Vote: new(uint64(1)), Commit: new(j)}, nil))
	require.NoError(t, w.Close())

	images := map[string]func(dir string){
		"A-rename-lost": func(string) {},
		"B-rename-kept": func(dir string) {
			c := snapRenameCfg(t, dir)
			require.NoError(t, os.Rename(filepath.Join(c.SnapDir(), "000000000000000a.snap.db"), c.BackendPath()))
		},
	}
	for name, mk := range images {
		t.Run(name, func(t *testing.T) {
			dir := t.TempDir()
			snapRenameCopyTree(t, base, dir)
			mk(dir)
			c := snapRenameCfg(t, dir)

			b, err := bootstrapBackend(c, true)
			require.NoError(t, err)
			require.NotNil(t, b.snapshot)
			require.Equal(t, j, b.snapshot.Metadata.GetIndex())
			require.Equal(t, j, b.ci.ConsistentIndex(), "the backend is not the snapshot's")
			tx := b.be.ReadTx()
			tx.RLock()
			_, vs := tx.UnsafeRange(snapRenameMarker, []byte("who"), nil, 0)
			tx.RUnlock()
			require.Equal(t, [][]byte{[]byte("snap")}, vs, "the backend's content is not the snapshot's")
			require.False(t, fileutil.Exist(filepath.Join(c.SnapDir(), "000000000000000a.snap.db")),
				"the snapshot's file is left after its recovery")
			b.Close()
		})
	}
}

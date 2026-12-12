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
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"go.uber.org/zap/zaptest"

	"go.etcd.io/etcd/server/v3/storage/backend"
	"go.etcd.io/etcd/server/v3/storage/schema"
	"go.etcd.io/etcd/server/v3/storage/wal"
)

// diskCI copies the data directory as it is on disk now (a crash image in which every write that
// reached the file system persisted) and reads the backend's consistent index and member count from
// the copy, never from the running server's buffers.
func diskCI(t *testing.T, dir string) (crashDir string, ci uint64, members int) {
	crashDir = t.TempDir()
	copyTree(t, dir, crashDir)
	be := backend.NewDefaultBackend(zaptest.NewLogger(t), filepath.Join(crashDir, "member", "snap", "db"))
	defer be.Close()
	ci, _ = schema.ReadConsistentIndex(be.ReadTx())
	ms, _ := schema.NewMembershipBackend(zaptest.NewLogger(t), be).MustReadMembersFromBackend()
	return crashDir, ci, len(ms)
}

// F12's reachability witness (etcd-grove, #84 7578014135): the backend's own batch timer (not a
// ForceCommit) commits the bootstrap conf entries' apply, at consistent index 1, while the first
// Save has not reached the disk. A crash then leaves an unsaved WAL beside a backend at index 1, and
// the next start bootstraps fresh: removeBackendDurably, wal.Discard, a first start.
func TestUnsavedWALTickerCommittedBackend(t *testing.T) {
	t.Cleanup(serverFeatureEnabled.Reset)
	dir := t.TempDir()
	cfg := unsavedAppliedCfg(t, dir)
	srv, err := NewServer(cfg)
	require.NoError(t, err)
	hold := &holdFirstSave{Storage: srv.r.storage, entered: make(chan struct{}), release: make(chan struct{})}
	srv.r.storage = hold
	srv.Start()

	<-hold.entered
	require.Eventually(t, func() bool { return srv.getAppliedIndex() >= 1 }, 10*time.Second, time.Millisecond,
		"the bootstrap entries were not applied before the Save")

	// Wait for the batch timer (BackendBatchInterval, 100ms by default) to commit the apply: poll the
	// file on disk. No ForceCommit.
	var crashDir string
	var ci uint64
	var members int
	deadline := time.Now().Add(10 * time.Second)
	for {
		crashDir, ci, members = diskCI(t, dir)
		if ci >= 1 || time.Now().After(deadline) {
			break
		}
		time.Sleep(20 * time.Millisecond)
	}
	t.Logf("crash image: consistent index %d, %d member(s) in the backend", ci, members)
	require.GreaterOrEqual(t, ci, uint64(1), "the batch timer did not commit the apply while the Save was held")
	require.Equal(t, 1, members, "the conf entry's member is in the committed backend")

	unsaved, err := wal.Unsaved(cfg.Logger, filepath.Join(crashDir, "member", "wal"))
	require.NoError(t, err)
	require.True(t, unsaved, "the crash image's WAL holds a Save")

	// The member that did not crash.
	close(hold.release)
	control := observe(t, srv)
	srv.HardStop()

	// Reboot from the crash image: a fresh start.
	cfg2 := unsavedAppliedCfg(t, crashDir)
	srv2, err := NewServer(cfg2)
	require.NoError(t, err, "restart from an unsaved WAL beside a ticker-committed backend")
	// The fresh start discarded the WAL and removed the backend: the WAL NewServer opened is a new one
	// and the backend starts below the bootstrap (bootstrapBackend's fresh branch).
	srv2.Start()
	restarted := observe(t, srv2)
	srv2.HardStop()

	t.Logf("control:   %+v", control)
	t.Logf("restarted: %+v", restarted)
	assert.Equal(t, control.members, restarted.members, "membership")
	assert.Equal(t, control.raftVoters, restarted.raftVoters, "raft's configuration")
	assert.Equal(t, control.backendCS, restarted.backendCS, "the backend's ConfState")
	assert.Equal(t, control.snapshotCS, restarted.snapshotCS, "the raft snapshot's ConfState")

	// The restarted member's WAL now holds a Save (a restart from it is not a fresh start).
	unsaved2, err := wal.Unsaved(cfg.Logger, filepath.Join(crashDir, "member", "wal"))
	require.NoError(t, err)
	assert.False(t, unsaved2, "the fresh start's WAL holds its Saves")
}

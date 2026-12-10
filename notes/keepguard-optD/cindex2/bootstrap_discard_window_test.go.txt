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
	"encoding/binary"
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"go.uber.org/zap/zaptest"
	"google.golang.org/protobuf/proto"

	bolt "go.etcd.io/bbolt"
	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/config"
	"go.etcd.io/etcd/server/v3/storage/wal"
	"go.etcd.io/etcd/server/v3/storage/wal/walpb"
	"go.etcd.io/raft/v3/raftpb"
)

// Evidence for notes/specs-only/ledger.md, "#92 tornwin" (etcd-grove; not an upstream test). Copy
// into server/etcdserver at the fork's ffcd2bf and run
//   go test ./etcdserver/ -run TestBootstrapDiscardWindowCrash
// (go1.27.3): it passes.
//
// A crash inside wal.Discard's window (after its rename of the WAL directory onto dir.tmp,
// before the fsync of the parent) on a WAL whose first Save was torn leaves one of two disks:
// the rename lost (the torn WAL still at member/wal) or kept (at member/wal.tmp). The backend
// is gone either way (removeBackendDurably ran and synced before Discard). Both restarts
// bootstrap as a member with no WAL.
func TestBootstrapDiscardWindowCrash(t *testing.T) {
	for _, renameKept := range []bool{false, true} {
		t.Run(map[bool]string{false: "rename-lost", true: "rename-kept"}[renameKept], func(t *testing.T) {
			urls, err := types.NewURLs([]string{"http://127.0.0.1:2380"})
			require.NoError(t, err)
			cluster, err := types.NewURLsMap("node0=http://127.0.0.1:2380")
			require.NoError(t, err)
			cfg := config.ServerConfig{
				Name:                "node0",
				DataDir:             t.TempDir(),
				PeerURLs:            urls,
				InitialPeerURLsMap:  cluster,
				InitialClusterToken: "tornwin",
				NewCluster:          true,
				BackendFreelistType: bolt.FreelistArrayType,
				TickMs:              100,
				ElectionTicks:       10,
				Logger:              zaptest.NewLogger(t),
			}
			boot := func() *bootstrappedServer {
				b, err := bootstrap(cfg)
				require.NoError(t, err)
				return b
			}

			// First boot: creates the WAL and the backend.
			b := boot()
			require.False(t, b.storage.wal.haveWAL)
			id := uint64(b.cluster.nodeID)
			ctx := b.raft.peers[0].Context
			require.NoError(t, b.storage.wal.w.Close())
			b.Close()

			// A torn first Save: its entry records written and synced, the state record not.
			w, err := wal.Open(cfg.Logger, cfg.WALDir(), &walpb.Snapshot{})
			require.NoError(t, err)
			_, _, _, err = w.ReadAll()
			require.NoError(t, err)
			cc := &raftpb.ConfChange{Type: raftpb.ConfChangeAddNode.Enum(), NodeId: new(id), Context: ctx}
			data, err := proto.Marshal(cc)
			require.NoError(t, err)
			ent := &raftpb.Entry{Type: raftpb.EntryConfChange.Enum(), Term: new(uint64(1)), Index: new(uint64(1)), Data: data}
			require.NoError(t, w.Save(&raftpb.HardState{}, []*raftpb.Entry{ent}))
			require.NoError(t, w.Close())
			tearLastFrame(t, cfg.WALDir())
			unsaved, err := wal.Unsaved(cfg.Logger, cfg.WALDir())
			require.NoError(t, err)
			require.True(t, unsaved)

			// The crash in Discard's window: the backend removed durably, the rename lost or kept.
			require.NoError(t, os.Remove(cfg.BackendPath()))
			if renameKept {
				require.NoError(t, os.Rename(cfg.WALDir(), cfg.WALDir()+".tmp"))
				require.False(t, wal.Exist(cfg.WALDir()))
			} else {
				require.True(t, wal.Exist(cfg.WALDir()))
			}

			// The restart bootstraps as a member with no WAL.
			b = boot()
			assert.False(t, b.storage.wal.haveWAL)
			assert.Len(t, b.raft.peers, 1, "raft not bootstrapped with its peers")
			_, err = os.Stat(cfg.WALDir() + ".tmp")
			assert.True(t, os.IsNotExist(err), "dir.tmp left behind")
			require.NoError(t, b.storage.wal.w.Close())
			b.Close()
			unsaved, err = wal.Unsaved(cfg.Logger, cfg.WALDir())
			require.NoError(t, err)
			assert.True(t, unsaved, "the new WAL holds saved state")
		})
	}
}

// tearLastFrame zeroes the last frame of the WAL's first segment (the fork's Save ends with a
// state record): what a crash leaves when the Save's entry frames reached the disk and its last
// frame did not (the preallocated segment's zeros in its place).
func tearLastFrame(t *testing.T, dir string) {
	t.Helper()
	p := filepath.Join(dir, "0000000000000000-0000000000000000.wal")
	b, err := os.ReadFile(p)
	require.NoError(t, err)
	off, last := 0, -1
	for off+8 <= len(b) {
		lw := binary.LittleEndian.Uint64(b[off : off+8])
		if lw == 0 {
			break
		}
		n := int(lw & ((1 << 56) - 1))
		pad := 0
		if lw&(1<<63) != 0 {
			pad = int((lw >> 56) & 0x7)
		}
		last = off
		off += 8 + n + pad
	}
	require.GreaterOrEqual(t, last, 0)
	for i := last; i < off; i++ {
		b[i] = 0
	}
	require.NoError(t, os.WriteFile(p, b, 0o600))
}

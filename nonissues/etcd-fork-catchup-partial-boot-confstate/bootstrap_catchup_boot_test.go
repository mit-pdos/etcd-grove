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
	"testing"
	"time"

	"github.com/stretchr/testify/require"
	"go.uber.org/zap/zaptest"

	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/config"
	"go.etcd.io/etcd/server/v3/etcdserver/api/membership"
	"go.etcd.io/etcd/server/v3/features"
	serverstorage "go.etcd.io/etcd/server/v3/storage"
	"go.etcd.io/etcd/server/v3/storage/schema"
	"go.etcd.io/etcd/server/v3/storage/wal"
	"go.etcd.io/raft/v3"
)

// catchUpBootCfg is a three-member new cluster; the local member is the one with the smallest ID,
// so that it is the first boot conf change (the voter a partial boot configuration of one holds).
func catchUpBootCfg(t *testing.T, dataDir string) (config.ServerConfig, []types.ID, *membership.RaftCluster) {
	lg := zaptest.NewLogger(t)
	// Peers on ports nothing listens on: isMemberBootstrapped's probes fail at once.
	cluster, err := types.NewURLsMap("a=http://127.0.0.1:1,b=http://127.0.0.1:2,c=http://127.0.0.1:3")
	require.NoError(t, err)
	cl, err := membership.NewClusterFromURLsMap(lg, "catchup-boot", cluster)
	require.NoError(t, err)
	ids := cl.MemberIDs() // sorted: the order of the boot conf changes (bootstrapRaftFromCluster)
	self := cl.Member(ids[0])
	urls, err := types.NewURLs(self.PeerURLs)
	require.NoError(t, err)
	return config.ServerConfig{
		Name:                self.Name,
		DataDir:             dataDir,
		PeerURLs:            urls,
		InitialPeerURLsMap:  cluster,
		InitialClusterToken: "catchup-boot",
		NewCluster:          true,
		BootstrapTimeout:    100 * time.Millisecond,
		TickMs:              10,
		ElectionTicks:       10,
		MaxRequestBytes:     1.5 * 1024 * 1024,
		Logger:              lg,
		ServerFeatureGate:   features.NewDefaultServerFeatureGate("test", lg),
	}, ids, cl
}

// writeCatchUpBootImage writes the disk of a boot member that crashed after its backend committed
// the first k boot conf changes (the timer's batch commit during the first Ready's apply) and
// before the raft loop's first Save: a WAL as wal.Create leaves it (metadata, the zero snapshot,
// no state record, no entry), and a backend at ci = k (term 1, the raft term 1 saved with it)
// whose members bucket holds the first k boot members.
func writeCatchUpBootImage(t *testing.T, cfg config.ServerConfig, ids []types.ID, cl *membership.RaftCluster, k int) {
	require.NoError(t, os.MkdirAll(cfg.SnapDir(), 0o700))
	w, err := wal.Create(cfg.Logger, cfg.WALDir(), marshalWALMetadata(uint64(ids[0]), uint64(cl.ID())))
	require.NoError(t, err)
	require.NoError(t, w.Close())

	be := serverstorage.OpenBackend(cfg, nil)
	mbe := schema.NewMembershipBackend(cfg.Logger, be)
	mbe.MustCreateBackendBuckets()
	for _, id := range ids[:k] {
		mbe.MustSaveMemberToBackend(cl.Member(id))
	}
	tx := be.BatchTx()
	tx.LockOutsideApply()
	schema.UnsafeCreateMetaBucket(tx)
	schema.UnsafeUpdateConsistentIndex(tx, uint64(k), 1)
	// The meta key "consistentIndexRaftTerm" (as writeCatchUpImage): index k, raft term 1.
	v := make([]byte, 16)
	binary.BigEndian.PutUint64(v[:8], uint64(k))
	binary.BigEndian.PutUint64(v[8:], 1)
	tx.UnsafePut(schema.Meta, []byte("consistentIndexRaftTerm"), v)
	tx.Unlock()
	require.NoError(t, be.Close())
}

// TestCatchUpBootPartialConfChanges: the restart of that member. Claim under test: the catch-up
// sees ci = k > 0 = the WAL's commit and writes a snapshot at k with the backend's partial
// configuration, so the member restarts with k of the 3 voters (at k = 1, alone, and elects
// itself). It does not: bootstrap finds the WAL unsaved and discards it with the backend
// (bootstrap.go, wal.Unsaved and removeBackendDurably) before the catch-up runs, and the member
// bootstraps fresh with its three peers.
func TestCatchUpBootPartialConfChanges(t *testing.T) {
	for _, k := range []int{1, 2} {
		cfg, ids, cl := catchUpBootCfg(t, t.TempDir())
		writeCatchUpBootImage(t, cfg, ids, cl, k)

		unsaved, err := wal.Unsaved(cfg.Logger, cfg.WALDir())
		require.NoError(t, err)
		require.True(t, unsaved, "k=%d: the crash image's WAL counts as unsaved", k)

		b, err := bootstrap(cfg)
		require.NoError(t, err)
		require.False(t, b.storage.wal.haveWAL, "k=%d: the unsaved WAL was restarted from", k)
		require.Len(t, b.raft.peers, 3, "k=%d: raft does not start with the three boot peers", k)
		ci, _ := schema.ReadConsistentIndex(b.storage.backend.be.ReadTx())
		require.Equal(t, uint64(0), ci, "k=%d: the backend at ci=k was kept", k)
		require.Equal(t, uint64(0), b.storage.wal.st.GetCommit(), "k=%d: hard state commit", k)
		require.Empty(t, b.storage.wal.ents, "k=%d: WAL entries", k)
		require.NoError(t, b.storage.wal.w.Close())
		b.Close()
		t.Logf("k=%d: bootstrapped fresh: haveWAL=false, %d peers, backend ci=0", k, len(b.raft.peers))
	}
}

// TestCatchUpBootPartialConfChangesWithoutGuard shows that the unsaved-WAL guard is what stands
// between the crash image and the claimed outcome: the WAL restart path run directly on it
// (bootstrapBackend and bootstrapWALFromSnapshot, as bootstrap would without the guard) writes a
// snapshot at k with k voters, and at k = 1 the restarted member is a single-voter cluster.
func TestCatchUpBootPartialConfChangesWithoutGuard(t *testing.T) {
	cfg, ids, cl := catchUpBootCfg(t, t.TempDir())
	writeCatchUpBootImage(t, cfg, ids, cl, 1)

	be, err := bootstrapBackend(cfg, true)
	require.NoError(t, err)
	defer be.Close()
	bwal, err := bootstrapWALFromSnapshot(cfg, be)
	require.NoError(t, err)
	defer bwal.w.Close()
	require.Equal(t, uint64(1), bwal.snapshot.GetMetadata().GetIndex(), "snapshot index")
	require.Equal(t, []uint64{uint64(ids[0])}, sortedIDs(bwal.snapshot.GetMetadata().GetConfState().GetVoters()), "snapshot voters")
	require.Equal(t, uint64(1), bwal.st.GetCommit(), "hard state commit")

	r := bootstrapRaftFromWAL(cfg, bwal)
	n := raft.RestartNode(r.config)
	defer n.Stop()
	require.Equal(t, []uint64{uint64(ids[0])}, voters(t, n), "raft's configuration")
	t.Logf("without the guard: snapshot at 1 with voters %v (of %v), raft voters %v",
		bwal.snapshot.GetMetadata().GetConfState().GetVoters(), ids, voters(t, n))
}

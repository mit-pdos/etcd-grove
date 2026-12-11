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
	"fmt"
	"path/filepath"
	"sort"
	"sync"
	"testing"
	"time"

	"github.com/stretchr/testify/require"
	"go.uber.org/zap/zaptest"

	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/config"
	"go.etcd.io/etcd/server/v3/etcdserver/api/membership"
	"go.etcd.io/etcd/server/v3/etcdserver/api/rafthttp"
	"go.etcd.io/etcd/server/v3/etcdserver/cindex"
	"go.etcd.io/etcd/server/v3/features"
	"go.etcd.io/etcd/server/v3/storage/wal"
)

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

// recordPeers records the transport's AddPeer calls.
type recordPeers struct {
	rafthttp.Transporter
	mu    sync.Mutex
	added []types.ID
}

func (r *recordPeers) AddPeer(id types.ID, urls []string) {
	r.mu.Lock()
	r.added = append(r.added, id)
	r.mu.Unlock()
	r.Transporter.AddPeer(id, urls)
}

func (r *recordPeers) addedPeers() []types.ID {
	r.mu.Lock()
	defer r.mu.Unlock()
	return append([]types.ID(nil), r.added...)
}

// interiorCfg is a three-member new cluster whose local member, node0, has the smallest member
// id, so that it is the first of the bootstrap's conf entries (they are in member id order).
func interiorCfg(t *testing.T, dataDir string) (config.ServerConfig, []types.ID) {
	urls, err := types.NewURLs([]string{"http://127.0.0.1:2380"})
	require.NoError(t, err)
	curls, err := types.NewURLs([]string{"http://127.0.0.1:2379"})
	require.NoError(t, err)
	cluster, err := types.NewURLsMap("node0=http://127.0.0.1:2380,node1=http://127.0.0.1:2390,node2=http://127.0.0.1:2391")
	require.NoError(t, err)
	lg := zaptest.NewLogger(t)
	var token string
	var ids []types.ID
	for n := 0; ; n++ {
		token = fmt.Sprintf("interior-%d", n)
		cl, err := membership.NewClusterFromURLsMap(lg, token, cluster)
		require.NoError(t, err)
		ids = cl.MemberIDs()
		sort.Slice(ids, func(i, j int) bool { return ids[i] < ids[j] })
		if cl.MemberByName("node0").ID == ids[0] {
			break
		}
	}
	return config.ServerConfig{
		Name:                   "node0",
		DataDir:                dataDir,
		PeerURLs:               urls,
		ClientURLs:             curls,
		InitialPeerURLsMap:     cluster,
		InitialClusterToken:    token,
		NewCluster:             true,
		SnapshotCount:          10,
		SnapshotCatchUpEntries: 5,
		TickMs:                 10,
		ElectionTicks:          10,
		MaxTxnOps:              128,
		MaxRequestBytes:        1.5 * 1024 * 1024,
		Logger:                 lg,
		ServerFeatureGate:      features.NewDefaultServerFeatureGate("test", lg),
		// No backend commit but NewServer's own ForceCommits and the one the test forces.
		BackendBatchInterval: time.Hour,
		BackendBatchLimit:    1 << 30,
	}, ids
}

func memberIDs(ms []*membership.Member) []types.ID {
	var ids []types.ID
	for _, m := range ms {
		ids = append(ids, m.ID)
	}
	sort.Slice(ids, func(i, j int) bool { return ids[i] < ids[j] })
	return ids
}

// F12's (A) (etcd-grove, #84 7579347796, step 1): a restart from a crash image at an interior index
// of the boot window, 0 < i < bootLen. A three-member first start; the first Save (the three
// bootstrap conf entries, commit 3) is synced; the backend commits after the first conf entry's apply
// and before the second's (the batch timer firing between them), and the member crashes there. The
// restart reads the members bucket (the first boot entry's member: the prefix), starts its transport
// with the prefix's peers, and completes the boot batch from the WAL: entries 2 and 3 are applied
// (index > consistent index 1), each AddMember adding the missing member to the bucket and memory and
// each AddPeer a new peer.
func TestRestartFromInteriorBootData(t *testing.T) {
	t.Cleanup(serverFeatureEnabled.Reset)
	dir := t.TempDir()
	cfg, ids := interiorCfg(t, dir)
	t.Logf("boot members (entry order): %v, local %v", ids, ids[0])
	srv, err := NewServer(cfg)
	require.NoError(t, err)
	require.Equal(t, ids[0], srv.MemberID())
	hold := &holdAfterFirstSave{holdFirstSave{Storage: srv.r.storage, entered: make(chan struct{}), release: make(chan struct{})}}
	srv.r.storage = hold
	ci := &commitBeforeApplying{ConsistentIndexer: srv.consistIndex, at: 2, commit: srv.be.ForceCommit,
		entered: make(chan struct{}), release: make(chan struct{})}
	srv.consistIndex = ci
	srv.Start()

	for _, c := range []chan struct{}{hold.entered, ci.entered} {
		select {
		case <-c:
		case <-time.After(10 * time.Second):
			t.Fatal("first Save or the commit before entry 2's apply not reached")
		}
	}
	// The crash: the synced first Save, and the backend at consistent index 1.
	crashDir := t.TempDir()
	copyTree(t, dir, crashDir)
	close(hold.release)
	close(ci.release)
	require.Eventually(t, func() bool { return len(srv.cluster.Members()) == 3 && srv.getAppliedIndex() >= 3 },
		10*time.Second, time.Millisecond)
	srv.HardStop()

	unsaved, err := wal.Unsaved(cfg.Logger, filepath.Join(crashDir, "member", "wal"))
	require.NoError(t, err)
	require.False(t, unsaved, "the crash image's WAL holds the synced first Save")
	dbPath := filepath.Join(crashDir, "member", "snap", "db")
	crashDB := readDB(t, dbPath)
	t.Logf("crash image db: %v", crashDB)
	cidx, term := dbIndex(t, dbPath)
	t.Logf("crash image db: consistent index %d, term %d", cidx, term)
	require.Equal(t, uint64(1), cidx, "the crash image's backend is at index 1, inside the boot window")
	require.Equal(t, 1, crashDB.buckets["members"], "the members bucket holds the first boot entry's member")

	cfg2, _ := interiorCfg(t, crashDir)
	srv2, err := NewServer(cfg2)
	require.NoError(t, err, "restart from a saved WAL beside a backend at index 1 of 3 boot entries")
	hs, _, err := srv2.r.raftStorage.InitialState()
	require.NoError(t, err)
	li, err := srv2.r.raftStorage.LastIndex()
	require.NoError(t, err)
	t.Logf("restart: WAL HardState %v, last index %d", hs, li)
	require.Equal(t, uint64(3), hs.GetCommit(), "the WAL's HardState commits the three boot entries")
	require.Equal(t, uint64(3), li)

	// After Recover: the members bucket's, the boot prefix.
	recovered := memberIDs(srv2.cluster.Members())
	t.Logf("members after Recover: %v", recovered)
	require.Equal(t, ids[:1], recovered, "Members() after Recover is the boot prefix")
	tr := srv2.r.transport.(*rafthttp.Transport)
	for _, id := range ids[1:] {
		require.Nil(t, tr.Get(id), "no transport peer yet for boot member %v beyond the prefix", id)
	}
	rec := &recordPeers{Transporter: srv2.r.transport}
	srv2.r.transport = rec

	srv2.Start()
	require.Eventually(t, func() bool { return srv2.getAppliedIndex() >= 3 }, 10*time.Second, time.Millisecond,
		"the boot entries beyond the image are replayed")
	replayed := memberIDs(srv2.cluster.Members())
	added := rec.addedPeers()
	t.Logf("members after replay: %v; AddPeer calls: %v", replayed, added)
	require.Equal(t, ids, replayed, "Members() after replay is the full boot set")
	require.ElementsMatch(t, ids[1:], added, "AddPeer for each missing boot peer")
	for _, id := range ids[1:] {
		require.NotNil(t, tr.Get(id), "transport peer for %v after replay", id)
	}
	srv2.HardStop()

	// The restarted backend holds the full boot set too.
	after := readDB(t, dbPath)
	cidx2, _ := dbIndex(t, dbPath)
	t.Logf("restarted db: %v; consistent index %d", after, cidx2)
	require.Equal(t, 3, after.buckets["members"], "members bucket after replay")
	require.GreaterOrEqual(t, cidx2, uint64(3))
}

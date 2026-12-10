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

	"github.com/stretchr/testify/require"
	"go.uber.org/zap/zaptest"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/config"
	"go.etcd.io/etcd/server/v3/etcdserver/api/membership"
	"go.etcd.io/etcd/server/v3/etcdserver/api/rafthttp"
	"go.etcd.io/etcd/server/v3/features"
	"go.etcd.io/etcd/server/v3/storage/wal"
)

// localLastCfg is a three-member new cluster whose local member, node0, has the LARGEST member id,
// so that it is the last of the bootstrap's conf entries (they are in member id order).
func localLastCfg(t *testing.T, dataDir string) (config.ServerConfig, []types.ID) {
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
		token = fmt.Sprintf("locallast-%d", n)
		cl, err := membership.NewClusterFromURLsMap(lg, token, cluster)
		require.NoError(t, err)
		ids = cl.MemberIDs()
		sort.Slice(ids, func(i, j int) bool { return ids[i] < ids[j] })
		if cl.MemberByName("node0").ID == ids[2] {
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
		BackendBatchInterval:   time.Hour,
		BackendBatchLimit:      1 << 30,
	}, ids
}

// LocalLastWindow is what a window test sees: the restarted server, held before applying the
// second boot entry, and the boot member ids in entry order (the local member last).
type LocalLastWindow struct {
	Srv *EtcdServer
	IDs []types.ID
}

// RunLocalLastRestart builds the crash image (three-member first start, local member last in entry
// order, synced first Save, backend committed after entry 1's apply: consistent index 1, members
// bucket = {ids[0]}, the local member absent), restarts from it (NewServer, Start) with the apply
// thread held just before entry 2's apply, runs window (the window: Members() = {ids[0]}, the
// local member not a member), then releases the apply, waits for the replay and checks the full
// boot set. Exported for the external test package (served gRPC/HTTP requests).
func RunLocalLastRestart(t *testing.T, window func(t *testing.T, w LocalLastWindow)) {
	t.Cleanup(serverFeatureEnabled.Reset)
	dir := t.TempDir()
	cfg, ids := localLastCfg(t, dir)
	t.Logf("boot members (entry order): %v, local %v (last)", ids, ids[2])
	srv, err := NewServer(cfg)
	require.NoError(t, err)
	require.Equal(t, ids[2], srv.MemberID())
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
	cidx, _ := dbIndex(t, dbPath)
	t.Logf("crash image db: %v; consistent index %d", crashDB, cidx)
	require.Equal(t, uint64(1), cidx)
	require.Equal(t, 1, crashDB.buckets["members"])

	// The restart.
	cfg2, _ := localLastCfg(t, crashDir)
	srv2, err := NewServer(cfg2)
	require.NoError(t, err)
	hs, _, err := srv2.r.raftStorage.InitialState()
	require.NoError(t, err)
	t.Logf("restart: WAL HardState %v", hs)
	recovered := memberIDs(srv2.cluster.Members())
	t.Logf("members after NewServer (Recover): %v; local %v present: %v", recovered, srv2.MemberID(),
		srv2.IsMemberExist(srv2.MemberID()))
	require.Equal(t, ids[:1], recovered, "Members() after Recover is the boot prefix, without the local member")
	tr := srv2.r.transport.(*rafthttp.Transport)
	t.Logf("transport peers after NewServer: %v=%v %v=%v", ids[0], tr.Get(ids[0]) != nil, ids[1], tr.Get(ids[1]) != nil)

	ci2 := &commitBeforeApplying{ConsistentIndexer: srv2.consistIndex, at: 2, commit: func() {},
		entered: make(chan struct{}), release: make(chan struct{})}
	srv2.consistIndex = ci2
	srv2.Start()
	select {
	case <-ci2.entered:
	case <-time.After(10 * time.Second):
		t.Fatal("the restart's apply of entry 2 not reached")
	}
	// The window: Start has run, the apply thread is held before entry 2 (the local member's
	// AddMember is entry 3).
	inWindow := memberIDs(srv2.cluster.Members())
	t.Logf("window: applied index %d, members %v, local present %v", srv2.getAppliedIndex(), inWindow,
		srv2.IsMemberExist(srv2.MemberID()))
	require.Equal(t, ids[:1], inWindow)
	// Let Start's goroutines run for a while in the window (publishV3, adjustTicks, cluster version
	// monitor, raft ticks).
	time.Sleep(500 * time.Millisecond)
	window(t, LocalLastWindow{Srv: srv2, IDs: ids})
	t.Logf("window: leader %v, applied index %d, members %v", srv2.Leader(), srv2.getAppliedIndex(),
		memberIDs(srv2.cluster.Members()))

	close(ci2.release)
	require.Eventually(t, func() bool { return srv2.getAppliedIndex() >= 3 }, 10*time.Second, time.Millisecond)
	replayed := memberIDs(srv2.cluster.Members())
	t.Logf("members after replay: %v", replayed)
	require.Equal(t, ids, replayed, "Members() after replay is the full boot set, local included")
	require.False(t, srv2.IsLearner())
	srv2.HardStop()
	after := readDB(t, dbPath)
	cidx2, _ := dbIndex(t, dbPath)
	t.Logf("restarted db: %v; consistent index %d", after, cidx2)
	require.Equal(t, 3, after.buckets["members"])
}

// TestRestartFromInteriorBootDataLocalLast: the in-process requests in the window: the learner
// check (EtcdServer.IsLearner, what the v3rpc interceptors, Maintenance.Status and /readyz's
// non_learner check call), a serializable Range, and the member list.
func TestRestartFromInteriorBootDataLocalLast(t *testing.T) {
	RunLocalLastRestart(t, func(t *testing.T, w LocalLastWindow) {
		s := w.Srv
		learner := s.IsLearner()
		t.Logf("window: IsLearner() = %v", learner)
		require.False(t, learner)
		ctx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
		defer cancel()
		resp, err := s.Range(ctx, &pb.RangeRequest{Key: []byte("foo"), Serializable: true})
		t.Logf("window: serializable Range: resp=%v err=%v", resp, err)
		require.NoError(t, err)
		ctx2, cancel2 := context.WithTimeout(context.Background(), 500*time.Millisecond)
		defer cancel2()
		_, err = s.Range(ctx2, &pb.RangeRequest{Key: []byte("foo")})
		t.Logf("window: linearizable Range: err=%v", err)
		require.Error(t, err, "no leader: a linearizable read cannot complete in the window")
	})
}

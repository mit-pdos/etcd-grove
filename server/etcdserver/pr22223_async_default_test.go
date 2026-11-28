package etcdserver

// pr-nocrash etcd#22223: what the interim axiom bootstrap.wp_proof_dist (etcd-grove,
// Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrapDist.lean) claims of bootstrap's raft
// configuration, against the PR's code. The axiom's post (bootOk's rnStartCfg) says the
// configuration bootstrap hands to raft.StartNode has AsyncStorageWrites = false. With the PR,
// raftConfig sets it from the server's feature gate, and the gate etcd_safe's deployment builds
// (features.NewDefaultServerFeatureGate, examples/etcd/dist/server/server.go:129, no feature set)
// answers RaftAsyncStorageWrites with its default, true at the PR head (etcd_features.go: "TODO:
// Default to true to validate this in CI, should default to false").

import (
	"path/filepath"
	"testing"
	"time"

	"go.uber.org/zap"

	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/config"
	"go.etcd.io/etcd/server/v3/features"
	"go.etcd.io/raft/v3"
)

func pr22223Cfg(t *testing.T) config.ServerConfig {
	lg := zap.NewNop()
	cl := types.URLsMap{"a": types.URLs{{Scheme: "http", Host: "127.0.0.1:1"}}}
	return config.ServerConfig{
		Name:                   "a",
		DataDir:                filepath.Join(t.TempDir(), "a.etcd"),
		InitialPeerURLsMap:     cl,
		PeerURLs:               cl["a"],
		ClientURLs:             types.URLs{{Scheme: "http", Host: "127.0.0.1:2"}},
		InitialClusterToken:    "pr22223",
		NewCluster:             true,
		TickMs:                 100,
		ElectionTicks:          10,
		SnapshotCount:          DefaultSnapshotCount,
		SnapshotCatchUpEntries: 1 << 48,
		MaxTxnOps:              128,
		MaxRequestBytes:        1536 * 1024,
		AutoCompactionMode:     "revision",
		BootstrapTimeout:       2 * time.Second,
		Logger:                 lg,
		ServerFeatureGate:      features.NewDefaultServerFeatureGate("a", lg),
	}
}

// raftConfig at the deployment's gate: AsyncStorageWrites is true.
func TestPR22223RaftConfigAsyncDefault(t *testing.T) {
	cfg := pr22223Cfg(t)
	c := raftConfig(cfg, 1, raft.NewMemoryStorage())
	if !c.AsyncStorageWrites {
		t.Fatalf("raftConfig: AsyncStorageWrites = false")
	}
	t.Logf("raftConfig at the default gate: AsyncStorageWrites = %v", c.AsyncStorageWrites)
}

// bootstrap at etcd_safe's deployment shape (one member, a fresh data directory, a new cluster):
// the raft configuration it returns (bootstrappedRaft.config, which newRaftNode hands to
// raft.StartNode) has AsyncStorageWrites = true, contrary to the axiom's rnStartCfg.noAsync.
func TestPR22223BootstrapAsyncDefault(t *testing.T) {
	cfg := pr22223Cfg(t)
	b, err := bootstrap(cfg)
	if err != nil {
		t.Fatalf("bootstrap: %v", err)
	}
	defer b.Close()
	if !b.raft.config.AsyncStorageWrites {
		t.Fatalf("bootstrap: raft config AsyncStorageWrites = false")
	}
	t.Logf("bootstrap's raft configuration: AsyncStorageWrites = %v", b.raft.config.AsyncStorageWrites)
}

// bootstrap with no feature gate (the axiom's precondition allows ServerFeatureGate = nil: before
// the PR bootstrap read the gate only under `if cfg.ServerFeatureGate != nil`, storage/backend.go):
// with the PR, raftConfig calls Enabled on the nil gate, and bootstrap panics.
func TestPR22223BootstrapNilGatePanics(t *testing.T) {
	cfg := pr22223Cfg(t)
	cfg.ServerFeatureGate = nil
	defer func() {
		r := recover()
		if r == nil {
			t.Fatalf("bootstrap with a nil feature gate did not panic")
		}
		t.Logf("bootstrap with a nil feature gate panics: %v", r)
	}()
	b, err := bootstrap(cfg)
	if err == nil {
		b.Close()
	}
}

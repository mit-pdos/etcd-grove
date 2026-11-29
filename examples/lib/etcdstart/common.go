// Package etcdstart is the examples' shared start of etcd: a member's configuration and server, its
// gRPC service on a listener, and a client of one address. Each function is what several examples
// did, verbatim, with what differed among them (the member's name, its addresses, the cluster's
// map and token) as parameters, so that it is translated and proved once
// (Proof/github_com/mit_pdos/etcd_grove/examples/lib/etcdstart/).
//
// Every function calls only what the proofs specify: etcdserver.NewServer (over bootstrap's
// contract), (*EtcdServer).Start, (*EtcdServer).RaftHandler, http.Serve and (*grpc.Server).Serve
// on goroutines, v3rpc.Server, net.Listen, clientv3.New. An error from a step is returned; the
// specs allow every step to fail.
package etcdstart

import (
	"net"
	"net/http"
	"time"

	"go.uber.org/zap"
	"google.golang.org/grpc"
	"google.golang.org/grpc/keepalive"

	"go.etcd.io/etcd/client/pkg/v3/types"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/config"
	"go.etcd.io/etcd/server/v3/etcdserver"
	"go.etcd.io/etcd/server/v3/etcdserver/api/v3rpc"
	"go.etcd.io/etcd/server/v3/features"
)

// The clients' timeouts, etcdctl's defaults (etcdctl/ctlv3/ctl.go; notes/client-timeouts-plan.md):
// the dial timeout; the timeout of one request (etcdctl's --command-timeout), in which every unary
// call of the examples is made (context.WithTimeout(context.Background(), RequestTimeout), the
// context cancelled after the call, as client/v3's documentation shows); and gRPC keepalive, a
// ping every KeepAliveTime of no reads (grpc raises it to its 10s floor), the connection closed
// when a ping is not answered within KeepAliveTimeout, so that a silently cut member's calls fail
// and the balancer moves on (notes/keepalive-plan.md).
const (
	DialTimeout      = 2 * time.Second
	RequestTimeout   = 5 * time.Second
	KeepAliveTime    = 2 * time.Second
	KeepAliveTimeout = 6 * time.Second
)

// WALBase is the directory of the members' WAL areas: member name's WAL is in the dedicated WAL
// directory WALBase + "/" + name + ".etcd" + "/wal" (etcd's --wal-dir, ServerConfig.DedicatedWALDir),
// alone in its area WALBase + "/" + name + ".etcd". The proofs model the WAL over the Linux file
// extension, which resolves only absolute paths under its roots: each member's area is a root that
// exists, empty, when the program starts (the closed theorems' premise etcdWalAreasInit; the tests
// make it so, walarea.Reset), and nothing but the WAL is in it. The data directory holds the backend
// and the snapshots only (see DataBase).
const WALBase = "/tmp/etcd-grove-wal"

// DataBase is the directory of the members' data directories: member name's data directory
// (ServerConfig.DataDir) is DataBase + "/" + name + ".etcd", an absolute path. The proofs model the
// backend's and the snapshots' files over the Linux file extension, which resolves only absolute paths
// under its roots: each member's data directory is a root that exists, empty, when the program starts
// (the closed theorems' premise etcdWalAreasInit; the tests make it so, walarea.Reset). Until
// 2026-11-19 it was relative (name + ".etcd"), which no claim of the file model can name
// (notes/datadir-relative-unsat.md).
const DataBase = "/tmp/etcd-grove-data"

// The snapshot settings of the examples that do not exercise snapshots: etcd's default snapshot
// count, and more catch-up entries than any run applies, so that raft's log is compacted at index
// 1 only and a leader never has to send a follower a snapshot (NewServer's spec allows any values
// since 2026-10-30; examples/etcd/partition takes snapshots often, SnapCount and SnapCatchUp there).
const (
	NoSnapCount   uint64 = etcdserver.DefaultSnapshotCount
	NoSnapCatchUp uint64 = 1 << 48
)

// newServer builds member name of a new cluster whose initial members' peer URLs are cluster and
// whose token is token: the member's peer URLs are peer, its one client URL http://client; the
// auto-compactor in revision mode keeping retention revisions, or off if retention is zero; a disk
// snapshot every snapCount applied entries, the log compacted to catchUp entries below a
// snapshot's index (etcd's --snapshot-count and --experimental-snapshot-catchup-entries; etcd also
// takes an in-memory snapshot, and compacts, every 100 applied entries).
func newServer(name string, peer types.URLs, client string, cluster types.URLsMap, token string,
	retention int64, snapCount uint64, catchUp uint64, lg *zap.Logger) (*etcdserver.EtcdServer, error) {
	return newServerMode(name, peer, client, cluster, token, "revision", retention, snapCount,
		catchUp, lg)
}

// newServerMode is newServer with the auto-compactor in mode (v3compactor.ModeRevision, retention
// revisions, or v3compactor.ModePeriodic, retention nanoseconds), or off if retention is zero.
func newServerMode(name string, peer types.URLs, client string, cluster types.URLsMap, token string,
	mode string, retention int64, snapCount uint64, catchUp uint64,
	lg *zap.Logger) (*etcdserver.EtcdServer, error) {
	cfg := config.ServerConfig{
		Name:    name,
		DataDir: DataBase + "/" + name + ".etcd",
		// the WAL in its own area, under WALBase (see WALBase)
		DedicatedWALDir: WALBase + "/" + name + ".etcd" + "/wal",
		// the initial members: a new cluster
		InitialPeerURLsMap:  cluster,
		PeerURLs:            peer,
		ClientURLs:          types.URLs{{Scheme: "http", Host: client}},
		InitialClusterToken: token,
		NewCluster:          true,
		// raft's clock (a positive tick: the raft node's ticker)
		TickMs:        100,
		ElectionTicks: 10,
		// the snapshot settings; etcd's default request limits
		SnapshotCount:          snapCount,
		SnapshotCatchUpEntries: catchUp,
		MaxTxnOps:              128,
		MaxRequestBytes:        1536 * 1024,
		// the auto-compactor: in revision mode the retention is a number of revisions, as a
		// time.Duration, in periodic mode a period (etcd's --auto-compaction-mode and
		// --auto-compaction-retention)
		AutoCompactionMode:      mode,
		AutoCompactionRetention: time.Duration(retention),
		// etcd's default token provider (embed's DefaultAuthToken "simple" and AuthTokenTTL 300),
		// whether or not auth is ever enabled: with auth disabled it starts nothing and is never
		// read (examples/premisefix/simpletoken)
		AuthToken: "simple",
		TokenTTL:  300,
		// NewServer's premises: a logger, pre-vote off (PreVote false, its zero value), a
		// non-negative compaction batch limit (zero), the server's feature gate (a
		// *featuregate.featureGate)
		Logger:            lg,
		ServerFeatureGate: features.NewDefaultServerFeatureGate(name, lg),
	}
	return etcdserver.NewServer(cfg)
}

// StartServer starts the one member of a new cluster: member name, whose cluster token is its
// name, with the one peer URL http://peerAddr (not served: the cluster has no other member) and
// the one client URL http://clientAddr.
func StartServer(name string, peerAddr string, clientAddr string,
	lg *zap.Logger) (*etcdserver.EtcdServer, error) {
	peer := types.URLs{{Scheme: "http", Host: peerAddr}}
	s, err := newServer(name, peer, clientAddr, types.URLsMap{name: peer}, name, 0, NoSnapCount,
		NoSnapCatchUp, lg)
	if err != nil {
		return nil, err
	}
	s.Start()
	return s, nil
}

// StartCompactingServer is StartServer in compaction mode: with the auto-compactor on, in revision
// mode, keeping retention revisions (retention positive), or, at retention zero, with it off and
// every compaction a client's (Kubernetes' deployment, whose API servers compact:
// examples/k8s/compactor).
func StartCompactingServer(name string, peerAddr string, clientAddr string, retention int64,
	lg *zap.Logger) (*etcdserver.EtcdServer, error) {
	peer := types.URLs{{Scheme: "http", Host: peerAddr}}
	s, err := newServerMode(name, peer, clientAddr, types.URLsMap{name: peer}, name, "revision",
		retention, NoSnapCount, NoSnapCatchUp, lg)
	if err != nil {
		return nil, err
	}
	s.Start()
	return s, nil
}

// StartPeriodicServer is StartServer with the auto-compactor on, in periodic mode, keeping the
// revisions of the last period (period at least 10ns: a shorter one busy-loops).
func StartPeriodicServer(name string, peerAddr string, clientAddr string, period time.Duration,
	lg *zap.Logger) (*etcdserver.EtcdServer, error) {
	peer := types.URLs{{Scheme: "http", Host: peerAddr}}
	s, err := newServerMode(name, peer, clientAddr, types.URLsMap{name: peer}, name, "periodic",
		int64(period), NoSnapCount, NoSnapCatchUp, lg)
	if err != nil {
		return nil, err
	}
	s.Start()
	return s, nil
}

// BuildServer builds member name of a new cluster whose initial members' peer URLs are cluster and
// whose token is token, its peer URLs peer and its one client URL http://client, with the
// snapshot settings snapCount and catchUp (newServer, the auto-compactor off), and serves nothing:
// for an example that keeps its listeners, to close them when it stops the member
// (examples/etcd/restart).
func BuildServer(name string, peer types.URLs, client string, cluster types.URLsMap, token string,
	snapCount uint64, catchUp uint64, lg *zap.Logger) (*etcdserver.EtcdServer, error) {
	return newServer(name, peer, client, cluster, token, 0, snapCount, catchUp, lg)
}

// NewMember builds member name of a new cluster whose initial members' peer URLs are cluster and
// whose token is token, its peer URLs peer (the one URL http://peerAddr) and its one client URL
// http://client, with the snapshot settings snapCount and catchUp (newServer), and serves its raft
// handler on a listener at peerAddr; it does not start it.
func NewMember(name string, peer types.URLs, peerAddr string, client string,
	cluster types.URLsMap, token string, snapCount uint64, catchUp uint64,
	lg *zap.Logger) (*etcdserver.EtcdServer, error) {
	s, err := newServer(name, peer, client, cluster, token, 0, snapCount, catchUp, lg)
	if err != nil {
		return nil, err
	}
	// the member's peer URL is served by its own transport (D21b's deployment fact)
	l, err := net.Listen("tcp", peerAddr)
	if err != nil {
		return nil, err
	}
	go http.Serve(l, s.RaftHandler())
	return s, nil
}

// StartMember starts member name of a new cluster: NewMember, then the server started.
func StartMember(name string, peer types.URLs, peerAddr string, client string,
	cluster types.URLsMap, token string, lg *zap.Logger) (*etcdserver.EtcdServer, error) {
	s, err := NewMember(name, peer, peerAddr, client, cluster, token, NoSnapCount, NoSnapCatchUp, lg)
	if err != nil {
		return nil, err
	}
	s.Start()
	return s, nil
}

// Serve serves the started member s's gRPC API (etcd's v3rpc.Server, no TLS, no extra
// interceptor) on a listener at addr, on a goroutine. The clients' keepalive pings are allowed
// every 5s, as etcd's embed does with its default GRPCKeepAliveMinTime (grpc's own default
// refuses a ping more often than every 5 minutes, which would close a keepalive client's
// connection).
func Serve(s *etcdserver.EtcdServer, addr string) error {
	gs := v3rpc.Server(s, nil, nil, grpc.KeepaliveEnforcementPolicy(keepalive.EnforcementPolicy{
		MinTime: 5 * time.Second,
	}))
	l, err := net.Listen("tcp", addr)
	if err != nil {
		return err
	}
	go gs.Serve(l)
	return nil
}

// NewClient connects a client to the one endpoint addr (a plain host:port, clientv3.New's premise
// plainEndpoint): NewClients of it.
func NewClient(addr string, lg *zap.Logger) (*clientv3.Client, error) {
	return NewClients([]string{addr}, lg)
}

// NewClients connects a client to the endpoints eps (plain host:ports), each call's attempt to one
// of them, configured as etcd's clients are in practice: the timeouts above (DialTimeout,
// keepalive) and etcd's default retries -- a read that fails with Unavailable is retried, on the
// next endpoint; a write is retried only after a refusal (a learner's, an authentication error),
// which the examples' members never send, so it is sent at most once (notes/read-retry-plan.md).
// No proxy (grpc.WithNoProxy): every connection goes to an endpoint itself, never through an HTTP
// CONNECT proxy that the process environment names (HTTPS_PROXY or https_proxy, which grpc-go's
// delegating resolver reads otherwise), so that a call reaches only the member serving the endpoint (notes/putget-dist-plan.md
// section 12, finding F1).
func NewClients(eps []string, lg *zap.Logger) (*clientv3.Client, error) {
	return clientv3.New(clientv3.Config{
		Endpoints:            eps,
		DialTimeout:          DialTimeout,
		DialKeepAliveTime:    KeepAliveTime,
		DialKeepAliveTimeout: KeepAliveTimeout,
		Logger:               lg,
		DialOptions:          []grpc.DialOption{grpc.WithNoProxy()},
	})
}

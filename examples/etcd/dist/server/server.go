// Package server is the program of an etcd member machine of etcd_safe
// (notes/etcd-dist-plan.md, §2). One process runs one member: Main builds the member from its
// configuration (etcdstart's newServerMode, with the server configuration a parameter), starts it,
// serves etcd's peer handler on its peer address, waits until it is ready, serves etcd's gRPC
// API on its client address, and runs until the machine crashes (a first start may instead stop
// gracefully before it serves clients: Config.StopAfter). The same Main is the machine's
// boot program after a crash: etcd's NewServer finds the member's WAL in its WAL area and restarts
// the member from it (bootstrap's haveWAL path); the initial cluster's map and token are then
// ignored by etcd.
//
// Written against the models' limits (etcd-grove#24; the plan's §2, U1-U3): plain TCP listeners at
// the configuration's addresses verbatim (net.Listen at an address the net extension's addrOk
// accepts, the same string in the member's URLs and in the clients' endpoints), http.Serve
// and grpc.Server.Serve on the program's own listeners (no cmux), insecure gRPC, no compression, no
// TLS. Two known gaps: v3rpc.Server installs otelgrpc.NewServerHandler, a stats handler the grpc
// model takes only from phase 7 S1 (U2); and rafthttp's client side (pipeline, stream, snapshot:
// http.Transport.RoundTrip, chunked bodies) is phase 7 S5.
//
// Since 2026-12-24 the machine's program (MainDeployment) picks at random, at every boot, between Main
// and etcd's own main (EtcdMain, etcdmain.go); why both, for now: MainDeploymentLogger.
//
// Nothing here is a copy of a driver's code: etcdstart's newServerMode is unexported and fixes the
// snapshot and token-provider settings, so the configuration is built here (the same fields, the
// examples' fixed values for the others: plan Q9).
package server

import (
	"net"
	"net/http"
	"os"
	"time"

	"github.com/goose-lang/primitive"
	"go.uber.org/zap"

	"go.etcd.io/etcd/client/pkg/v3/types"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/pkg/v3/featuregate"
	"go.etcd.io/etcd/server/v3/config"
	"go.etcd.io/etcd/server/v3/embed"
	"go.etcd.io/etcd/server/v3/etcdserver"
	"go.etcd.io/etcd/server/v3/etcdserver/api/etcdhttp"
	"go.etcd.io/etcd/server/v3/etcdserver/api/v3discovery"
	"go.etcd.io/etcd/server/v3/features"
	"go.etcd.io/etcd/server/v3/storage/wal"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// Peer is one initial member of the cluster: its name and its peer address (its one peer URL is
// http://Addr).
type Peer struct {
	Name string
	Addr string
}

// Config is a member's configuration: the deployment's (Lean: Deployment, Member, ServerCfg) as
// one member sees it. Its data directory is etcdstart.DataBase/<Name>.etcd and its WAL area
// etcdstart.WALBase/<Name>.etcd (the WAL in its wal subdirectory), as every example's member.
type Config struct {
	Name    string // this member's name (Lean: nameOk)
	Peer    string // its peer address, served by etcd's peer handler; its entry in Cluster
	Client  string // its client address, served by etcd's gRPC API, verbatim the clients' endpoint
	Health  string // the address of its health endpoints (deployment.Member's); empty: not served
	Cluster []Peer // the initial cluster, this member included
	Token   string // the cluster's token (etcd's --initial-cluster-token)
	// The server configuration (Lean: ServerCfg; the same at every member).
	CompactorMode string // deployment.CompactorRevision or CompactorPeriodic (ignored when Retention is 0)
	Retention     int64  // revisions (revision mode) or nanoseconds (periodic); 0: no auto-compactor
	SnapCount     uint64 // a disk snapshot every SnapCount applied entries (etcd's --snapshot-count)
	CatchUp       uint64 // raft's log kept CatchUp entries below a snapshot
	Auth          bool   // the deployment runs with auth (its clients enable it); the server configuration is the same either way
	// etcd's corruption checks (deployment.ServerCfg's): the periodic KV hash check's period (0:
	// off), the compaction hash check's (0: its feature gate off), in nanoseconds, and the initial
	// check at a restart (its feature gate).
	CorruptCheckTime     int64
	CompactHashCheckTime int64
	InitialCorruptCheck  bool
	Quota                int64 // the database's quota in bytes (etcd's --quota-backend-bytes); 0: etcd's default
	// Use the blocking defrag implementation on this member.
	BlockingDefrag bool
	// Stop a first start gracefully, this many nanoseconds after it is ready (0: never).
	StopAfter int64
	// Discovery, if not empty, are the client addresses of the discovery service: this member registers
	// there, under Token, and learns the other members, instead of being given Cluster.
	Discovery []string
}

// holdForever keeps the process alive: a member runs until its machine crashes.
func holdForever() {
	for {
		time.Sleep(time.Hour)
	}
}

// ConfigOf is member i's configuration in the deployment d (0 <= i < len(d.Members)).
func ConfigOf(d deployment.Deployment, i int) Config {
	var cl []Peer
	for _, m := range d.Members {
		cl = append(cl, Peer{Name: m.Name, Addr: m.Peer})
	}
	m := d.Members[i]
	return Config{Name: m.Name, Peer: m.Peer, Client: m.Client, Health: m.Health, Cluster: cl, Token: d.Token,
		CompactorMode: d.Cfg.CompactorMode, Retention: d.Cfg.Retention, SnapCount: d.Cfg.SnapCount,
		CatchUp: d.Cfg.CatchUp, Auth: d.Cfg.Auth, CorruptCheckTime: d.Cfg.CorruptCheckTime,
		CompactHashCheckTime: d.Cfg.CompactHashCheckTime, InitialCorruptCheck: d.Cfg.InitialCorruptCheck,
		Quota: d.Cfg.Quota, BlockingDefrag: m.BlockingDefrag, StopAfter: m.StopAfter,
		Discovery: d.DiscoveryService().Endpoints()}
}

// MainDiscovery is member i's machine of d's discovery service, with no logging (MainDiscoveryLogger).
func MainDiscovery(d deployment.Deployment, i int) {
	MainDiscoveryLogger(d, i, zap.NewNop())
}

// MainDiscoveryLogger is member i's machine of d's discovery service: if d is well formed, an ordinary
// etcd member of that cluster (MainDeploymentLogger of deployment.DiscoveryService). It checks all of d, as
// every machine does.
func MainDiscoveryLogger(d deployment.Deployment, i int, lg *zap.Logger) {
	if deployment.WellFormed(d) != nil {
		return
	}
	MainDeploymentLogger(d.DiscoveryService(), i, lg)
}

// MainDeployment is member i's machine of the deployment d (Lean: serverProg d i), with no logging
// (MainDeploymentLogger).
func MainDeployment(d deployment.Deployment, i int) {
	MainDeploymentLogger(d, i, zap.NewNop())
}

// MainDeploymentLogger is member i's machine of the deployment d, logging to lg: if d is well
// formed (deployment.WellFormed) and has a member i, member i's configuration (ConfigOf) run either by
// MainLogger, our own start of etcd, or by etcd's own main (EtcdMain), which logs its errors to standard
// error, not to lg; otherwise it returns at once. The choice is made at every boot, so a member can crash
// under one and recover under the other.
func MainDeploymentLogger(d deployment.Deployment, i int, lg *zap.Logger) {
	if deployment.WellFormed(d) != nil || i < 0 || i >= len(d.Members) {
		return
	}
	c := ConfigOf(d, i)
	// TODO: run etcd's own main only, and remove MainLogger. For now a random choice between the two,
	// because MainLogger checks one thing etcd's main does not: it panics if the initial corruption
	// check fails, so the theorem rules that failure out. etcd's main logs the error and exits, which
	// the theorem allows, so running it alone would lose the check.
	// A member with a health address always runs MainLogger: etcd's main would serve /health only together
	// with /metrics (--listen-metrics-urls), whose promhttp handler is not specified. Revisit once it is
	// translated and proved.
	if c.Health != "" || primitive.RandomUint64()%2 == 0 {
		MainLogger(c, lg)
		return
	}
	EtcdMain(c)
}

// MainBootOnly is member i's machine of the deployment d up to etcd's NewServer, for the boot-only
// crash theorem (#92 M3, the member-disk facade's skeleton): the same checks as MainDeploymentLogger
// and MainLogger (deployment.WellFormed, member i, no proxy, the member in its cluster), and the
// theorem's deployment class (bootOnlyClass), then NewServer on member i's configuration (ConfigOf),
// with no logging, and it returns. A deployment that fails a check makes it return at once, so that
// the Lean statement needs no premise about the deployment. On a crash the machine reruns it from its
// files: a first start, or a restart from the WAL. The server is not started and nothing is served.
func MainBootOnly(d deployment.Deployment, i int) {
	if deployment.WellFormed(d) != nil {
		return
	}
	if !bootOnlyClass(d) {
		return
	}
	if i < 0 || i >= len(d.Members) {
		return
	}
	c := ConfigOf(d, i)
	if proxyEnvSet() {
		return
	}
	if !inCluster(c) {
		return
	}
	if _, err := etcdserver.NewServer(serverConfig(c, zap.NewNop())); err != nil {
		return
	}
}

// bootOnlyClass says whether d is of the boot-only theorem's class (theorem A's): auth off, no
// auto-compactor (Retention 0), and no workload whose cluster grants leases (authLease, leaseCatchup,
// leaseExpiry, locks, recipes, leasing: Lean's lmOf d = .none).
func bootOnlyClass(d deployment.Deployment) bool {
	if d.Cfg.Auth || d.Cfg.Retention != 0 {
		return false
	}
	for _, w := range d.Workloads {
		if w.Kind == deployment.AuthLease || w.Kind == deployment.LeaseCatchup || w.Kind == deployment.LeaseExpiry || w.Kind == deployment.Locks || w.Kind == deployment.Recipes || w.Kind == deployment.Leasing {
			return false
		}
	}
	return true
}

// serverConfig is the member's etcd configuration: c's, with the examples' fixed values for the
// rest (etcdstart's newServerMode and StartMemberAuth).
func serverConfig(c Config, lg *zap.Logger) config.ServerConfig {
	cluster := types.URLsMap{}
	for _, p := range c.Cluster {
		// with a discovery service, the member itself only (as embed's PeerURLsMapAndToken)
		if len(c.Discovery) == 0 || p.Name == c.Name {
			cluster[p.Name] = types.URLs{{Scheme: "http", Host: p.Addr}}
		}
	}
	mode := c.CompactorMode
	if c.Retention == 0 {
		mode = ""
	}
	cfg := config.ServerConfig{
		Name:                    c.Name,
		DataDir:                 etcdstart.DataBase + "/" + c.Name + ".etcd",
		DedicatedWALDir:         etcdstart.WALBase + "/" + c.Name + ".etcd" + "/wal",
		InitialPeerURLsMap:      cluster,
		PeerURLs:                types.URLs{{Scheme: "http", Host: c.Peer}},
		ClientURLs:              types.URLs{{Scheme: "http", Host: c.Client}},
		InitialClusterToken:     c.Token,
		NewCluster:              true,
		TickMs:                  100,
		ElectionTicks:           10,
		SnapshotCount:           c.SnapCount,
		SnapshotCatchUpEntries:  c.CatchUp,
		MaxTxnOps:               128,
		MaxRequestBytes:         1536 * 1024,
		QuotaBackendBytes:       c.Quota,
		AutoCompactionMode:      mode,
		AutoCompactionRetention: time.Duration(c.Retention),
		Logger:                  lg,
		ServerFeatureGate:       featureGate(c, lg),
		InitialCorruptCheck:     c.InitialCorruptCheck,
		CorruptCheckTime:        time.Duration(c.CorruptCheckTime),
		CompactHashCheckTime:    time.Duration(c.CompactHashCheckTime),
		// etcd's default token provider (embed's DefaultAuthToken "simple" and AuthTokenTTL 300),
		// with auth on or off: with auth disabled it starts nothing and is never read
		// (examples/premisefix/simpletoken)
		AuthToken: "simple",
		TokenTTL:  300,
	}
	if len(c.Discovery) > 0 {
		cfg.DiscoveryCfg = v3discovery.DiscoveryConfig{
			Token: c.Token,
			// embed's defaults
			ConfigSpec: clientv3.ConfigSpec{
				Endpoints:        c.Discovery,
				DialTimeout:      embed.DefaultDiscoveryDialTimeout,
				RequestTimeout:   embed.DefaultDiscoveryRequestTimeOut,
				KeepAliveTime:    embed.DefaultDiscoveryKeepAliveTime,
				KeepAliveTimeout: embed.DefaultDiscoveryKeepAliveTimeOut,
				Secure:           &clientv3.SecureConfig{InsecureTransport: true},
				Auth:             &clientv3.AuthConfig{},
			},
		}
	}
	return cfg
}

// featureGate is etcd's default server feature gate with c's corruption checks: InitialCorruptCheck
// as c says, CompactHashCheck on exactly when its period is positive. NonBlockingDefrag is on unless this member
// requests blocking defrag. All three features allow changing their defaults (two alpha and one
// beta, all unlocked), so the calls succeed without logging. Enabled then
// answers as etcd's embed's --feature-gates (SetFromMap) would; SetFromMap's own log line formats
// an atomic.Value with %v, which the verified fmt model does not cover (#99).
func featureGate(c Config, lg *zap.Logger) featuregate.FeatureGate {
	fg := features.NewDefaultServerFeatureGate(c.Name, lg)
	if m, ok := fg.(featuregate.MutableFeatureGate); ok {
		m.OverrideDefault(features.InitialCorruptCheck, c.InitialCorruptCheck)
		m.OverrideDefault(features.CompactHashCheck, c.CompactHashCheckTime > 0)
		m.OverrideDefault(features.NonBlockingDefrag, !c.BlockingDefrag)
	}
	return fg
}

// proxyEnvSet says whether the environment names an HTTP proxy: one of the variables net/http's
// ProxyFromEnvironment reads a proxy from (golang.org/x/net/http/httpproxy's FromEnvironment:
// HTTP_PROXY or http_proxy for http URLs, HTTPS_PROXY or https_proxy for https URLs) nonempty.
// NO_PROXY and REQUEST_METHOD only ever turn a proxy off, so they are not read.
func proxyEnvSet() bool {
	return os.Getenv("HTTP_PROXY") != "" || os.Getenv("http_proxy") != "" ||
		os.Getenv("HTTPS_PROXY") != "" || os.Getenv("https_proxy") != ""
}

// inCluster says whether c's own name and peer address are an entry of its initial cluster.
func inCluster(c Config) bool {
	for _, p := range c.Cluster {
		if p.Name == c.Name && p.Addr == c.Peer {
			return true
		}
	}
	return false
}

// Main runs one member with no logging (MainLogger).
func Main(c Config) {
	MainLogger(c, zap.NewNop())
}

// MainLogger runs one member (see the package doc), logging to lg. An error from a step ends it
// (and the process) without a panic: the theorem then has nothing to say about this member's
// later behavior, and its peers see it as a member that never answers.
func MainLogger(c Config, lg *zap.Logger) {
	// No proxy (notes/etcd-dist-plan.md, "Interim transport"): net/http's ProxyFromEnvironment, which
	// rafthttp's and leasehttp's round trippers use (etcd's transport.NewTransport), would send this
	// member's requests to its peers to the proxy instead. Read before any use of net/http, which
	// reads the environment once (envProxyFunc's sync.Once); nothing in the process sets it.
	if proxyEnvSet() {
		return
	}
	if !inCluster(c) {
		return
	}
	// a first start, or a restart from the WAL
	cfg := serverConfig(c, lg)
	restart := wal.Exist(cfg.WALDir())
	s, err := etcdserver.NewServer(cfg)
	if err != nil {
		return
	}
	// The initial corruption check passes: at a restart (embed's memberInitialized: the WAL exists),
	// before the member starts, its hash of the key space at its revision agrees with every peer's
	// that answers at that revision with the same compaction revision (as etcd's embed runs it; embed
	// exits on its error, here it is a failed check). Its only other error, reading the member's own
	// hash, cannot happen (bbolt's ForEach fails only by its visitor, which never does).
	if restart && c.InitialCorruptCheck {
		if err := s.CorruptionChecker().InitialCheck(); err != nil {
			panic("dist server: the initial corruption check failed: " + err.Error())
		}
	}
	s.Start()
	pl, err := net.Listen("tcp", c.Peer)
	if err != nil {
		return
	}
	// etcd's full peer handler (plan Q8), as embed serves it: raft, /members, /members/promote,
	// /leases and /leases/internal (a follower's TimeToLive and KeepAlive forwarded to the leader),
	// the hash and downgrade paths, /version. Served after Start, as embed does (StartEtcd starts the
	// server before servePeers): the lease handlers wait on the server's apply wait, which start
	// makes. http.Serve(l, h) is (&http.Server{Handler: h}).Serve(l).
	go http.Serve(pl, etcdhttp.NewPeerHandler(lg, s))
	// etcd's health endpoints (/health, /livez, /readyz) on an address of their own, as embed's serveMetrics
	// serves them at --listen-metrics-urls: started once the server is, before it is ready (a liveness probe
	// is answered while the member still catches up). Not embed's: /metrics, on the same mux there.
	var hl net.Listener // nil: no health endpoints
	if c.Health != "" {
		hl, err = net.Listen("tcp", c.Health)
		if err != nil {
			return
		}
		mux := http.NewServeMux()
		etcdhttp.HandleHealth(lg, mux, s)
		go http.Serve(hl, mux)
	}
	// Clients are served only once the member is ready (review F4): after a crash the backend may lag
	// the WAL until the replay re-applies what the power loss took from bbolt; ReadyNotify closes once
	// the member's own publish entry is applied, after every entry committed before the crash (etcd's
	// embed waits the same way before serving clients). TODO(proof): whether the server's specs can
	// give ReadyNotify this meaning (plan D6).
	<-s.ReadyNotify()
	// A graceful stop of a first start, before it serves clients: Stop hands leadership over if this
	// member leads, joins the server's goroutines and closes the WAL and the backend. The machine's
	// next crash restarts the member from what Stop left.
	if !restart && c.StopAfter > 0 {
		time.Sleep(time.Duration(c.StopAfter))
		if hl != nil {
			hl.Close()
		}
		s.Stop()
		return
	}
	// etcd's gRPC API on the client address (etcdstart.Serve: insecure gRPC, no extra interceptor,
	// the clients' keepalive pings allowed every 5 s, served on a goroutine). TODO(model):
	// v3rpc.Server installs otelgrpc.NewServerHandler (phase 7 S1).
	if err := etcdstart.Serve(s, c.Client); err != nil {
		return
	}
	holdForever()
}

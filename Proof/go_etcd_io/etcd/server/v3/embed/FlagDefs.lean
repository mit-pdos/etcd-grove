/-
**The flags of etcd's configuration** (`embed.Config.AddFlags`; real start-up, 2026-12-24; Lean-first, no Rocq
counterpart).

`AddFlags` binds 107 flags of a `FlagSet`: most to the configuration's own fields, some to objects it allocates
(`FlagLocs`: lists of URLs and of strings, whose values `etcdmain` copies to the configuration after the parsing), two
to `rafthttp`'s timeouts, one to the feature gate. `embed.flagBindings` lists them in Go's order.

* `FlagVals`: the texts of the URL flags; the other allocated values are never set by our command lines, and
  `ownFlagVals l v` has them at their defaults.
* `ParsedRefs`: the references of a configuration read from the command line.

`flagBindings` and `flagNames` follow `config.go`'s text line by line.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Defs
public import Proof.go_etcd_io.etcd.pkg.v3.flags.Defs
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.ParsePeerURL
public import Proof.go_etcd_io.etcd.server.v3.features.Defs
public import Proof.flag.Bound
public import Proof.runtime.StartCell

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- The references of a parsed configuration: `NewConfig`'s, and the slices the flags without a value leave (any
references: `embedCfg_valid` asks that they are empty). -/
structure embed.ParsedRefs extends embed.CfgRefs where
  listenClientHttp : GoSlice
  listenMetrics : GoSlice
  endpoints : GoSlice
  cipherSuites : GoSlice
  clientHostnames : GoSlice
  peerCNs : GoSlice
  peerHostnames : GoSlice

/-- The flag values `AddFlags` allocates. -/
structure embed.FlagLocs where
  listenPeer : Loc := null
  listenClient : Loc := null
  listenClientHttp : Loc := null
  listenMetrics : Loc := null
  maxStreams : Loc := null
  advertisePeer : Loc := null
  advertiseClient : Loc := null
  endpoints : Loc := null
  clientHostnames : Loc := null
  peerCNs : Loc := null
  peerHostnames : Loc := null
  cipherSuites : Loc := null
  cors : Loc := null
  hosts : Loc := null
  logOutputs : Loc := null

/-- The texts of the URL flags, empty for a flag without a URL. -/
structure embed.FlagVals where
  listenPeer : GoString := go!"http://localhost:2380"
  listenClient : GoString := go!"http://localhost:2379"
  listenClientHttp : GoString := go!""
  listenMetrics : GoString := go!""
  advertisePeer : GoString := go!"http://localhost:2380"
  advertiseClient : GoString := go!"http://localhost:2379"

/-- The names of `AddFlags`' flags, in its order. -/
def embed.flagNames : List GoString :=
   [go!"data-dir",
    go!"wal-dir",
    go!"listen-peer-urls",
    go!"listen-client-urls",
    go!"listen-client-http-urls",
    go!"listen-metrics-urls",
    go!"max-wals",
    go!"name",
    go!"snapshot-count",
    go!"heartbeat-interval",
    go!"election-timeout",
    go!"initial-election-tick-advance",
    go!"quota-backend-bytes",
    go!"backend-bbolt-freelist-type",
    go!"backend-batch-interval",
    go!"backend-batch-limit",
    go!"max-txn-ops",
    go!"max-request-bytes",
    go!"grpc-keepalive-min-time",
    go!"grpc-keepalive-interval",
    go!"grpc-keepalive-timeout",
    go!"socket-reuse-port",
    go!"socket-reuse-address",
    go!"max-concurrent-streams",
    go!"raft-read-timeout",
    go!"raft-write-timeout",
    go!"initial-advertise-peer-urls",
    go!"advertise-client-urls",
    go!"discovery-endpoints",
    go!"discovery-token",
    go!"discovery-dial-timeout",
    go!"discovery-request-timeout",
    go!"discovery-keepalive-time",
    go!"discovery-keepalive-timeout",
    go!"discovery-insecure-transport",
    go!"discovery-insecure-skip-tls-verify",
    go!"discovery-cert",
    go!"discovery-key",
    go!"discovery-cacert",
    go!"discovery-user",
    go!"discovery-password",
    go!"discovery-srv",
    go!"discovery-srv-name",
    go!"initial-cluster",
    go!"initial-cluster-token",
    go!"strict-reconfig-check",
    go!"pre-vote",
    go!"cert-file",
    go!"key-file",
    go!"client-cert-file",
    go!"client-key-file",
    go!"client-cert-auth",
    go!"client-crl-file",
    go!"client-cert-allowed-hostname",
    go!"trusted-ca-file",
    go!"auto-tls",
    go!"peer-cert-file",
    go!"peer-key-file",
    go!"peer-client-cert-file",
    go!"peer-client-key-file",
    go!"peer-client-cert-auth",
    go!"peer-trusted-ca-file",
    go!"peer-auto-tls",
    go!"self-signed-cert-validity",
    go!"peer-crl-file",
    go!"peer-cert-allowed-cn",
    go!"peer-cert-allowed-hostname",
    go!"cipher-suites",
    go!"peer-skip-client-san-verification",
    go!"tls-min-version",
    go!"tls-max-version",
    go!"cors",
    go!"host-whitelist",
    go!"logger",
    go!"log-outputs",
    go!"log-level",
    go!"log-format",
    go!"enable-log-rotation",
    go!"log-rotation-config-json",
    go!"auto-compaction-retention",
    go!"auto-compaction-mode",
    go!"enable-pprof",
    go!"metrics",
    go!"enable-distributed-tracing",
    go!"distributed-tracing-address",
    go!"distributed-tracing-service-name",
    go!"distributed-tracing-instance-id",
    go!"distributed-tracing-sampling-rate",
    go!"auth-token",
    go!"bcrypt-cost",
    go!"auth-token-ttl",
    go!"enable-grpc-gateway",
    go!"corrupt-check-time",
    go!"compact-hash-check-time",
    go!"compaction-batch-limit",
    go!"compaction-sleep-interval",
    go!"watch-progress-notify-interval",
    go!"downgrade-check-time",
    go!"warning-apply-duration",
    go!"warning-unary-request-duration",
    go!"memory-mlock",
    go!"bootstrap-defrag-threshold-megabytes",
    go!"max-learners",
    go!"snapshot-catchup-entries",
    go!"unsafe-no-fsync",
    go!"force-new-cluster",
    go!"feature-gates"]

theorem embed.flagNames_ok : flag.bindingsOk embed.flagNames := by
  unfold flag.bindingsOk flag.nameOk
  constructor <;> decide

/-- The state of a list of URLs whose text is `s`: none, or one plain URL. -/
def embed.urlsSt [GooseExts] [GoGlobalContext] (s : GoString) : flags.URLsSt :=
  if s = [] then { allowed := [go!""] }
  else { texts := [s], urls := [netutil.peerURLOf s], allowed := [go!""] }

/-- **The flags `AddFlags` binds** for the configuration at `p`, whose discovery configuration's records are at
`secure` and `auth` and whose feature gate is `gate`, to the values allocated at `l`. -/
def embed.flagBindings [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] (p secure auth gate : Loc) (l : embed.FlagLocs) : flag.Bindings :=
   [(go!"data-dir", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"Dir" p)),
    (go!"wal-dir", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"WalDir" p)),
    (go!"listen-peer-urls", flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty l.listenPeer),
    (go!"listen-client-urls", flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty l.listenClient),
    (go!"listen-client-http-urls", flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty l.listenClientHttp),
    (go!"listen-metrics-urls", flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty l.listenMetrics),
    (go!"max-wals", flag.ptrValue _root_.Perennial.flag.uintValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"MaxWalFiles" p)),
    (go!"name", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"Name" p)),
    (go!"snapshot-count", flag.ptrValue _root_.Perennial.flag.uint64Value.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"SnapshotCount" p)),
    (go!"heartbeat-interval", flag.ptrValue _root_.Perennial.flag.uintValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"TickMs" p)),
    (go!"election-timeout", flag.ptrValue _root_.Perennial.flag.uintValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"ElectionMs" p)),
    (go!"initial-election-tick-advance", flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"InitialElectionTickAdvance" p)),
    (go!"quota-backend-bytes", flag.ptrValue _root_.Perennial.flag.int64Value.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"QuotaBackendBytes" p)),
    (go!"backend-bbolt-freelist-type", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"BackendFreelistType" p)),
    (go!"backend-batch-interval", flag.ptrValue _root_.Perennial.flag.durationValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"BackendBatchInterval" p)),
    (go!"backend-batch-limit", flag.ptrValue _root_.Perennial.flag.intValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"BackendBatchLimit" p)),
    (go!"max-txn-ops", flag.ptrValue _root_.Perennial.flag.uintValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"MaxTxnOps" p)),
    (go!"max-request-bytes", flag.ptrValue _root_.Perennial.flag.uintValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"MaxRequestBytes" p)),
    (go!"grpc-keepalive-min-time", flag.ptrValue _root_.Perennial.flag.durationValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"GRPCKeepAliveMinTime" p)),
    (go!"grpc-keepalive-interval", flag.ptrValue _root_.Perennial.flag.durationValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"GRPCKeepAliveInterval" p)),
    (go!"grpc-keepalive-timeout", flag.ptrValue _root_.Perennial.flag.durationValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"GRPCKeepAliveTimeout" p)),
    (go!"socket-reuse-port", flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.SocketOpts go!"ReusePort" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"SocketOpts" p))),
    (go!"socket-reuse-address", flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.SocketOpts go!"ReuseAddress" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"SocketOpts" p))),
    (go!"max-concurrent-streams", flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.uint32Value.ty l.maxStreams),
    (go!"raft-read-timeout", flag.ptrValue _root_.Perennial.flag.durationValue.ty (globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.ConnReadTimeout)),
    (go!"raft-write-timeout", flag.ptrValue _root_.Perennial.flag.durationValue.ty (globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.ConnWriteTimeout)),
    (go!"initial-advertise-peer-urls", flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty l.advertisePeer),
    (go!"advertise-client-urls", flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty l.advertiseClient),
    (go!"discovery-endpoints", flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue.ty l.endpoints),
    (go!"discovery-token", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.DiscoveryConfig go!"Token" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DiscoveryCfg" p))),
    (go!"discovery-dial-timeout", flag.ptrValue _root_.Perennial.flag.durationValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.ConfigSpec go!"DialTimeout" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.DiscoveryConfig go!"ConfigSpec" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DiscoveryCfg" p)))),
    (go!"discovery-request-timeout", flag.ptrValue _root_.Perennial.flag.durationValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.ConfigSpec go!"RequestTimeout" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.DiscoveryConfig go!"ConfigSpec" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DiscoveryCfg" p)))),
    (go!"discovery-keepalive-time", flag.ptrValue _root_.Perennial.flag.durationValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.ConfigSpec go!"KeepAliveTime" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.DiscoveryConfig go!"ConfigSpec" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DiscoveryCfg" p)))),
    (go!"discovery-keepalive-timeout", flag.ptrValue _root_.Perennial.flag.durationValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.ConfigSpec go!"KeepAliveTimeout" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.DiscoveryConfig go!"ConfigSpec" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DiscoveryCfg" p)))),
    (go!"discovery-insecure-transport", flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.SecureConfig go!"InsecureTransport" secure)),
    (go!"discovery-insecure-skip-tls-verify", flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.SecureConfig go!"InsecureSkipVerify" secure)),
    (go!"discovery-cert", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.SecureConfig go!"Cert" secure)),
    (go!"discovery-key", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.SecureConfig go!"Key" secure)),
    (go!"discovery-cacert", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.SecureConfig go!"Cacert" secure)),
    (go!"discovery-user", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.AuthConfig go!"Username" auth)),
    (go!"discovery-password", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.v3.AuthConfig go!"Password" auth)),
    (go!"discovery-srv", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DNSCluster" p)),
    (go!"discovery-srv-name", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DNSClusterServiceName" p)),
    (go!"initial-cluster", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"InitialCluster" p)),
    (go!"initial-cluster-token", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"InitialClusterToken" p)),
    (go!"strict-reconfig-check", flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"StrictReconfigCheck" p)),
    (go!"pre-vote", flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"PreVote" p)),
    (go!"cert-file", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"CertFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"ClientTLSInfo" p))),
    (go!"key-file", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"KeyFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"ClientTLSInfo" p))),
    (go!"client-cert-file", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"ClientCertFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"ClientTLSInfo" p))),
    (go!"client-key-file", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"ClientKeyFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"ClientTLSInfo" p))),
    (go!"client-cert-auth", flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"ClientCertAuth" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"ClientTLSInfo" p))),
    (go!"client-crl-file", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"CRLFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"ClientTLSInfo" p))),
    (go!"client-cert-allowed-hostname", flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.StringsValue.ty l.clientHostnames),
    (go!"trusted-ca-file", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"TrustedCAFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"ClientTLSInfo" p))),
    (go!"auto-tls", flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"ClientAutoTLS" p)),
    (go!"peer-cert-file", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"CertFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"PeerTLSInfo" p))),
    (go!"peer-key-file", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"KeyFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"PeerTLSInfo" p))),
    (go!"peer-client-cert-file", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"ClientCertFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"PeerTLSInfo" p))),
    (go!"peer-client-key-file", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"ClientKeyFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"PeerTLSInfo" p))),
    (go!"peer-client-cert-auth", flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"ClientCertAuth" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"PeerTLSInfo" p))),
    (go!"peer-trusted-ca-file", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"TrustedCAFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"PeerTLSInfo" p))),
    (go!"peer-auto-tls", flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"PeerAutoTLS" p)),
    (go!"self-signed-cert-validity", flag.ptrValue _root_.Perennial.flag.uintValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"SelfSignedCertValidity" p)),
    (go!"peer-crl-file", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"CRLFile" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"PeerTLSInfo" p))),
    (go!"peer-cert-allowed-cn", flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.StringsValue.ty l.peerCNs),
    (go!"peer-cert-allowed-hostname", flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.StringsValue.ty l.peerHostnames),
    (go!"cipher-suites", flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.StringsValue.ty l.cipherSuites),
    (go!"peer-skip-client-san-verification", flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo go!"SkipClientSANVerify" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"PeerTLSInfo" p))),
    (go!"tls-min-version", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"TlsMinVersion" p)),
    (go!"tls-max-version", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"TlsMaxVersion" p)),
    (go!"cors", flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty l.cors),
    (go!"host-whitelist", flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue.ty l.hosts),
    (go!"logger", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"Logger" p)),
    (go!"log-outputs", flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue.ty l.logOutputs),
    (go!"log-level", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"LogLevel" p)),
    (go!"log-format", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"LogFormat" p)),
    (go!"enable-log-rotation", flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"EnableLogRotation" p)),
    (go!"log-rotation-config-json", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"LogRotationConfigJSON" p)),
    (go!"auto-compaction-retention", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"AutoCompactionRetention" p)),
    (go!"auto-compaction-mode", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"AutoCompactionMode" p)),
    (go!"enable-pprof", flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"EnablePprof" p)),
    (go!"metrics", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"Metrics" p)),
    (go!"enable-distributed-tracing", flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"EnableDistributedTracing" p)),
    (go!"distributed-tracing-address", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DistributedTracingAddress" p)),
    (go!"distributed-tracing-service-name", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DistributedTracingServiceName" p)),
    (go!"distributed-tracing-instance-id", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DistributedTracingServiceInstanceID" p)),
    (go!"distributed-tracing-sampling-rate", flag.ptrValue _root_.Perennial.flag.intValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DistributedTracingSamplingRatePerMillion" p)),
    (go!"auth-token", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"AuthToken" p)),
    (go!"bcrypt-cost", flag.ptrValue _root_.Perennial.flag.uintValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"BcryptCost" p)),
    (go!"auth-token-ttl", flag.ptrValue _root_.Perennial.flag.uintValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"AuthTokenTTL" p)),
    (go!"enable-grpc-gateway", flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"EnableGRPCGateway" p)),
    (go!"corrupt-check-time", flag.ptrValue _root_.Perennial.flag.durationValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"CorruptCheckTime" p)),
    (go!"compact-hash-check-time", flag.ptrValue _root_.Perennial.flag.durationValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"CompactHashCheckTime" p)),
    (go!"compaction-batch-limit", flag.ptrValue _root_.Perennial.flag.intValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"CompactionBatchLimit" p)),
    (go!"compaction-sleep-interval", flag.ptrValue _root_.Perennial.flag.durationValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"CompactionSleepInterval" p)),
    (go!"watch-progress-notify-interval", flag.ptrValue _root_.Perennial.flag.durationValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"WatchProgressNotifyInterval" p)),
    (go!"downgrade-check-time", flag.ptrValue _root_.Perennial.flag.durationValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DowngradeCheckTime" p)),
    (go!"warning-apply-duration", flag.ptrValue _root_.Perennial.flag.durationValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"WarningApplyDuration" p)),
    (go!"warning-unary-request-duration", flag.ptrValue _root_.Perennial.flag.durationValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"WarningUnaryRequestDuration" p)),
    (go!"memory-mlock", flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"MemoryMlock" p)),
    (go!"bootstrap-defrag-threshold-megabytes", flag.ptrValue _root_.Perennial.flag.uintValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"BootstrapDefragThresholdMegabytes" p)),
    (go!"max-learners", flag.ptrValue _root_.Perennial.flag.intValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"MaxLearners" p)),
    (go!"snapshot-catchup-entries", flag.ptrValue _root_.Perennial.flag.uint64Value.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"SnapshotCatchUpEntries" p)),
    (go!"unsafe-no-fsync", flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"UnsafeNoFsync" p)),
    (go!"force-new-cluster", flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"ForceNewCluster" p)),
    (go!"feature-gates", interface.mkOk (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #gate)]

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem embed.flagBindings_names (p secure auth gate : Loc) (l : embed.FlagLocs) :
    (embed.flagBindings p secure auth gate l).map Prod.fst = embed.flagNames := rfl

/-- **The values `AddFlags` allocates**, the URL flags' being `v`, the others at their defaults. -/
def embed.ownFlagVals (l : embed.FlagLocs) (v : embed.FlagVals) : IProp GF :=
  iprop("VlistenPeer" ∷ flags.ownUniqueURLs l.listenPeer (embed.urlsSt v.listenPeer) ∗
    "VlistenClient" ∷ flags.ownUniqueURLs l.listenClient (embed.urlsSt v.listenClient) ∗
    "VlistenClientHttp" ∷ flags.ownUniqueURLs l.listenClientHttp (embed.urlsSt v.listenClientHttp) ∗
    "VlistenMetrics" ∷ flags.ownUniqueURLs l.listenMetrics (embed.urlsSt v.listenMetrics) ∗
    "VadvertisePeer" ∷ flags.ownUniqueURLs l.advertisePeer (embed.urlsSt v.advertisePeer) ∗
    "VadvertiseClient" ∷ flags.ownUniqueURLs l.advertiseClient (embed.urlsSt v.advertiseClient) ∗
    "VmaxStreams" ∷ l.maxStreams ↦ (W32 4294967295) ∗
    "Vendpoints" ∷ flags.ownUniqueStrings l.endpoints [] ∗
    "VclientHostnames" ∷ flags.ownStrings l.clientHostnames [] ∗
    "VpeerCNs" ∷ flags.ownStrings l.peerCNs [] ∗
    "VpeerHostnames" ∷ flags.ownStrings l.peerHostnames [] ∗
    "VcipherSuites" ∷ flags.ownStrings l.cipherSuites [] ∗
    "Vcors" ∷ flags.ownUniqueURLs l.cors { texts := [go!"*"], allowed := [go!"*"] } ∗
    "Vhosts" ∷ flags.ownUniqueStrings l.hosts [go!"*"] ∗
    "VlogOutputs" ∷ flags.ownUniqueStrings l.logOutputs [go!"default"])

/-- **`rafthttp`'s two timeouts**, that `main`'s flags may set before the first goroutine: five seconds, writable for the holder of the package state
(`ownInitLb`) and read-only for good once the start is over (`startCell`, `Proof/runtime/StartCell.lean`). `rafthttp`'s package fact gives both. A holder
borrows one at a time. -/
def embed.raftTimeouts : IProp GF :=
  iprop(startCell (globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.ConnReadTimeout) (W64 5000000000 : w64) ∗
    startCell (globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.ConnWriteTimeout) (W64 5000000000 : w64))

instance embed.raftTimeouts_persistent : Persistent (embed.raftTimeouts (GF := GF) (hG := hG)) := by
  unfold embed.raftTimeouts; infer_instance

end defs

end EtcdGrove
end Perennial

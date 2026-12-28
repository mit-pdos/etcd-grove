/-
**The vocabulary of `embed`'s configuration** (`server/embed/config.go`; real start-up, 2026-12-24): the strings of a
`[]url.URL` field, the values of the package variables the configuration's methods read, and what the methods need of
a URL's host. `Config` is one record (`c`, a variable: CLAUDE.md, "Records"); each spec takes `p ↦{dq} c` and the
slices it reads.

The package's initializer is not specified (it asks the kernel for the machine's default host): `embed.varsInit` is
the part of its package fact these methods need, taken by their specs; the package fact will be this and more.
-/
module

public import Perennial.Spec.strings.TrimSpace
public import GeneratedProof.go_etcd_io.etcd.server.v3.embed
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.ClusterStr
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.HostDefs
public import Proof.net.http.Boundary
public import Spec.go_etcd_io.etcd.client.pkg.v3.tlsutil.GetTLSVersion

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- A plain URL's string: `http://host`. -/
def embed.urlStr [GooseExts] (u : _root_.Perennial.net.url.URL) : GoString := go!"http://" ++ u.Host'

/-- **`checkHostURLs`'s condition on a URL**: scheme `http`, a host `h:p` with `h` non-empty, neither holding a `:`,
`[` or `]`. -/
def embed.hostURLOk [GooseExts] (u : _root_.Perennial.net.url.URL) : Prop :=
  u.Scheme' = go!"http" ∧ ∃ h p : GoString, u.Host' = h ++ W8 58 :: p ∧ h ≠ [] ∧
    ∀ c ∈ h ++ p, c ≠ W8 58 ∧ c ≠ W8 91 ∧ c ≠ W8 93

/-- **`checkBindURLs`'s condition on a URL**: scheme `http`, a host `h:p` with `h` a canonical dotted IPv4 address. -/
def embed.bindURLOk [GooseExts] (u : _root_.Perennial.net.url.URL) : Prop :=
  u.Scheme' = go!"http" ∧ ∃ h p : GoString, u.Host' = h ++ W8 58 :: p ∧ netutil.ipv4Host h ∧
    ∀ c ∈ h ++ p, c ≠ W8 58 ∧ c ≠ W8 91 ∧ c ≠ W8 93

/-- A dotted IPv4 address is not `localhost`. -/
theorem embed.ipv4Host_ne_localhost {h : GoString} (hh : netutil.ipv4Host h) : ¬ h = go!"localhost" := by
  rintro rfl
  rcases netutil.ipv4Host_bytes hh (W8 108) (by decide) with h | h <;> revert h <;> decide

/-- `c'` is `c` but for the fields `setupLogging` sets: the logger, its builder, the outputs, and the TLS configurations'
handshake callbacks. -/
def embed.sameButLogging [GooseExts] (c c' : go_etcd_io.etcd.server.v3.embed.Config) : Prop :=
  c' = { c with
    logger' := c'.logger', LogOutputs' := c'.LogOutputs', ZapLoggerBuilder' := c'.ZapLoggerBuilder'
    ClientTLSInfo' := { c.ClientTLSInfo' with HandshakeFailure' := c'.ClientTLSInfo'.HandshakeFailure' }
    PeerTLSInfo' := { c.PeerTLSInfo' with HandshakeFailure' := c'.PeerTLSInfo'.HandshakeFailure' } }

/-- **What `Validate` tests of the fields but the URLs, the logging and the feature gate**, with no discovery and no
tracing. -/
structure embed.validCfg [GooseExts] (c : go_etcd_io.etcd.server.v3.embed.Config) : Prop where
  clusterState : c.ClusterState' = go!"new" ∨ c.ClusterState' = go!"existing"
  noDNS : c.DNSCluster' = go!""
  noEndpoints : c.DiscoveryCfg'.ConfigSpec'.Endpoints'.len = W64 0
  noDiscoveryToken : c.DiscoveryCfg'.Token' = go!""
  tick : 0 < uint.Z c.TickMs'
  election : 5 * uint.Z c.TickMs' ≤ uint.Z c.ElectionMs' ∧ uint.Z c.ElectionMs' ≤ 50000
  advertiseClient : c.AdvertiseClientUrls' ≠ slice.nil
  compactionMode : c.AutoCompactionMode' = go!"revision" ∨ c.AutoCompactionMode' = go!"periodic"
  noTracing : c.EnableDistributedTracing' = false
  compactHashCheck : 0 < sint.Z c.CompactHashCheckTime'
  tlsVersions : ∃ v w, tlsutil.versionOf c.TlsMinVersion' = some v ∧ tlsutil.versionOf c.TlsMaxVersion' = some w ∧
    (w = W16 0 ∨ uint.Z v ≤ uint.Z w)
  noCiphers : c.CipherSuites'.len = W64 0

/-- `c` with no discovery endpoints and no discovery token. -/
def embed.withoutDiscovery [GooseExts] (c : go_etcd_io.etcd.server.v3.embed.Config) : go_etcd_io.etcd.server.v3.embed.Config :=
  { c with DiscoveryCfg' := { c.DiscoveryCfg' with
      Token' := go!"", ConfigSpec' := { c.DiscoveryCfg'.ConfigSpec' with Endpoints' := slice.nil } } }

/-- **What `Validate` tests of the discovery settings**, at the endpoints `eps`: neither endpoints nor a token; or both, no
blank endpoint, and no initial cluster given. -/
def embed.discoverySet [GooseExts] (c : go_etcd_io.etcd.server.v3.embed.Config) (eps : List GoString) : Prop :=
  (eps = [] ∧ c.DiscoveryCfg'.Token' = go!"") ∨
    (eps ≠ [] ∧ c.DiscoveryCfg'.Token' ≠ go!"" ∧ c.InitialCluster' = go!"" ∧ ∀ e ∈ eps, _root_.Perennial.strings.trimSpace e ≠ go!"")

theorem embed.validCfg.without [GooseExts] {c : go_etcd_io.etcd.server.v3.embed.Config} (h : embed.validCfg c) :
    embed.validCfg (embed.withoutDiscovery c) :=
  { h with noEndpoints := rfl, noDiscoveryToken := rfl }

theorem embed.validCfg_same [GooseExts] {c c' : go_etcd_io.etcd.server.v3.embed.Config}
    (h : embed.sameButLogging c c') (hc : embed.validCfg c) : embed.validCfg c' := by
  unfold embed.sameButLogging at h
  rw [h]
  exact { hc with }

/-- The configuration after `UpdateDefaultClusterFromName(dflt)`, of the advertised peer URLs `us`: the initial cluster
is this member's own when a name was set and the cluster is still the default `dflt`. -/
def embed.defaultedCluster [GooseExts] (c : go_etcd_io.etcd.server.v3.embed.Config) (dflt : GoString)
    (us : List _root_.Perennial.net.url.URL) : go_etcd_io.etcd.server.v3.embed.Config :=
  { c with InitialCluster' := if c.Name' ≠ go!"default" ∧ c.InitialCluster' = dflt then
      types.clusterStr (us.map fun u => (if c.Name' = go!"" then go!"default" else c.Name', embed.urlStr u))
    else c.InitialCluster' }

/-- The references `NewConfig` allocates: the URL slices, the outputs, the maps, the mutex, the discovery
configuration's two records and the feature gate. -/
structure embed.CfgRefs where
  listenPeer : GoSlice
  listenClient : GoSlice
  advertisePeer : GoSlice
  advertiseClient : GoSlice
  logOutputs : GoSlice
  cors : GoMap
  hosts : GoMap
  flagsSet : GoMap
  loggerMu : Loc
  secure : Loc
  auth : Loc
  gate : Loc

/-- **The configuration `NewConfig` returns** (etcd's defaults), at the references `r` and the default log level
`lvl`; every other field zero. -/
def embed.defaultCfg [GooseExts] [GoGlobalContext] (r : embed.CfgRefs) (lvl : GoString) :
    go_etcd_io.etcd.server.v3.embed.Config :=
  { (zeroValDef : go_etcd_io.etcd.server.v3.embed.Config) with
      MaxWalFiles' := W64 5
      Name' := go!"default"
      SnapshotCount' := W64 10000
      SnapshotCatchUpEntries' := W64 5000
      MaxTxnOps' := W64 128
      MaxRequestBytes' := W64 1572864
      MaxConcurrentStreams' := W32 4294967295
      WarningApplyDuration' := W64 100000000
      WarningUnaryRequestDuration' := W64 300000000
      GRPCKeepAliveMinTime' := W64 5000000000
      GRPCKeepAliveInterval' := W64 7200000000000
      GRPCKeepAliveTimeout' := W64 20000000000
      TickMs' := W64 100
      ElectionMs' := W64 1000
      InitialElectionTickAdvance' := true
      ListenPeerUrls' := r.listenPeer
      ListenClientUrls' := r.listenClient
      AdvertisePeerUrls' := r.advertisePeer
      AdvertiseClientUrls' := r.advertiseClient
      ClusterState' := go!"new"
      InitialCluster' := go!"default=http://localhost:2380"
      InitialClusterToken' := go!"etcd-cluster"
      StrictReconfigCheck' := true
      Metrics' := go!"basic"
      CORS' := r.cors
      HostWhitelist' := r.hosts
      AuthToken' := go!"simple"
      BcryptCost' := W64 10
      AuthTokenTTL' := W64 300
      SelfSignedCertValidity' := W64 1
      TlsMinVersion' := go!"TLS1.2"
      PreVote' := true
      loggerMu' := r.loggerMu
      Logger' := go!"zap"
      LogFormat' := go!"json"
      LogOutputs' := r.logOutputs
      LogLevel' := lvl
      LogRotationConfigJSON' :=
        go!"{\"maxsize\": 100, \"maxage\": 0, \"maxbackups\": 0, \"localtime\": false, \"compress\": false}"
      EnableGRPCGateway' := true
      DowngradeCheckTime' := W64 5000000000
      MaxLearners' := W64 1
      DistributedTracingAddress' := go!"localhost:4317"
      DistributedTracingServiceName' := go!"etcd"
      CompactHashCheckTime' := W64 60000000000
      DiscoveryCfg' :=
        { (zeroValDef : go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery.DiscoveryConfig) with
            ConfigSpec' :=
              { (zeroValDef : go_etcd_io.etcd.client.v3.ConfigSpec) with
                  DialTimeout' := W64 2000000000
                  RequestTimeout' := W64 5000000000
                  KeepAliveTime' := W64 2000000000
                  KeepAliveTimeout' := W64 6000000000
                  Secure' := r.secure
                  Auth' := r.auth } }
      AutoCompactionMode' := go!"periodic"
      AutoCompactionRetention' := go!"0"
      ServerFeatureGate' := interface.mkOk
        (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #r.gate
      FlagsExplicitlySet' := r.flagsSet }

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **What `embed`'s methods read of its package variables** (persistent; nothing writes them after the
initializer): the compactor modes and the default advertised URLs, and the machine's default host, any string and
any error (`netutil.GetDefaultHost`'s answer). -/
def embed.varsInit : IProp GF :=
  iprop(globalAddr go_etcd_io.etcd.server.v3.embed.CompactorModePeriodic ↦□ go!"periodic" ∗
    globalAddr go_etcd_io.etcd.server.v3.embed.CompactorModeRevision ↦□ go!"revision" ∗
    globalAddr go_etcd_io.etcd.server.v3.embed.DefaultInitialAdvertisePeerURLs ↦□ go!"http://localhost:2380" ∗
    globalAddr go_etcd_io.etcd.server.v3.embed.DefaultAdvertiseClientURLs ↦□ go!"http://localhost:2379" ∗
    (∃ h : GoString, globalAddr go_etcd_io.etcd.server.v3.embed.defaultHostname ↦□ h) ∗
    ∃ st : GoInterface, globalAddr go_etcd_io.etcd.server.v3.embed.defaultHostStatus ↦□ st)

theorem embed.varsInit_modes : embed.varsInit (GF := GF) (hG := hG) ⊢ iprop(
    globalAddr go_etcd_io.etcd.server.v3.embed.CompactorModePeriodic ↦□ go!"periodic" ∗
    globalAddr go_etcd_io.etcd.server.v3.embed.CompactorModeRevision ↦□ go!"revision") := by
  unfold embed.varsInit
  iintro ⟨#H1, #H2, -⟩
  iframe #

theorem embed.varsInit_urls : embed.varsInit (GF := GF) (hG := hG) ⊢ iprop(
    globalAddr go_etcd_io.etcd.server.v3.embed.DefaultInitialAdvertisePeerURLs ↦□ go!"http://localhost:2380" ∗
    globalAddr go_etcd_io.etcd.server.v3.embed.DefaultAdvertiseClientURLs ↦□ go!"http://localhost:2379") := by
  unfold embed.varsInit
  iintro ⟨-, -, #H1, #H2, -⟩
  iframe #

theorem embed.varsInit_host : embed.varsInit (GF := GF) (hG := hG) ⊢ iprop(
    (∃ h : GoString, globalAddr go_etcd_io.etcd.server.v3.embed.defaultHostname ↦□ h) ∗
    ∃ st : GoInterface, globalAddr go_etcd_io.etcd.server.v3.embed.defaultHostStatus ↦□ st) := by
  unfold embed.varsInit
  iintro ⟨-, -, -, -, H⟩
  iexact H

instance embed.varsInit_persistent : Persistent (embed.varsInit (GF := GF)) := by
  unfold embed.varsInit; infer_instance

/-- The two records of the default discovery configuration. -/
def embed.ownDiscovery (secure auth : Loc) : IProp GF :=
  iprop(secure ↦ ({ (zeroValDef : _root_.Perennial.go_etcd_io.etcd.client.v3.SecureConfig) with InsecureTransport' := true }) ∗
    auth ↦ (zeroValDef : _root_.Perennial.go_etcd_io.etcd.client.v3.AuthConfig))

end defs

end EtcdGrove
end Perennial

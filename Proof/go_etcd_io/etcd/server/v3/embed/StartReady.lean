/-
**What `embed.StartEtcd` starts from** (`server/embed/etcd.go:110`; p2-su-start, 2026-12-25; Lean-first, no Rocq counterpart).

* `StartIn`: the pure data of a start: the configuration's URL lists, its initial cluster, the client's URL, the feature gate, the TLS versions, the
  compaction's retention.
* `startCfgOk d c`: what the configuration `c`'s fields satisfy. **`noMetrics` is a restriction of this proof**: no `--listen-metrics-urls`
  (`serveMetrics` is not verified). The others: one client URL, no TLS, no discovery, no tracing, no debugging handler, a WAL directory of its own.
* `startedCfg d c`: the configuration of the running `Etcd`: `c`, after the TLS versions are filled in. `serverCfg d c im cluster`: the
  configuration that `NewServer` gets, `im` saying that there is an initial cluster.
* `serverAsk`: the two contracts that a member's storage gives: `isMemberInitialized`'s reads, and `NewServer`'s.
* `startReady`: what `StartEtcd` needs once the configuration is validated.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.StartParts
public import Proof.go_etcd_io.etcd.server.v3.embed.SrvCfgOf
public import Proof.go_etcd_io.etcd.server.v3.embed.StartServer
public import Spec.go_etcd_io.etcd.server.v3.embed.parseCompactionRetention

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (Config Etcd)

/-- See the file header. -/
structure embed.StartIn [GooseExts] where
  us : embed.CfgURLs
  /-- the client's URL -/
  u : _root_.Perennial.net.url.URL
  /-- the initial cluster's entries -/
  es : List (GoString × GoString)
  /-- the feature gate, its known features and those set -/
  g : Loc
  K : GMap GoString _root_.Perennial.go_etcd_io.etcd.pkg.v3.featuregate.FeatureSpec
  E : GMap GoString Bool
  /-- the least and the greatest TLS version -/
  vn : w16
  vx : w16
  /-- the compaction's retention -/
  ret : w64

/-- See the file header. -/
structure embed.startCfgOk [GooseExts] [GoGlobalContext] (d : embed.StartIn) (c : Config) : Prop where
  noMetrics : c.ListenMetricsUrls'.len = W64 0
  oneClient : d.us.listenClient = [d.u]
  bindClient : embed.bindURLOk d.u
  bindPeers : ∀ u ∈ d.us.listenPeer, embed.bindURLOk u
  fewPeers : d.us.listenPeer.length < 2 ^ 30
  minVersion : tlsutil.versionOf c.TlsMinVersion' = some d.vn
  maxVersion : tlsutil.versionOf c.TlsMaxVersion' = some d.vx
  client : embed.plainClient c
  clients : embed.clientsCfgOk c
  noAutoTLS : c.PeerAutoTLS' = false
  noPeerTLS : c.PeerTLSInfo'.CertFile' = go!"" ∧ c.PeerTLSInfo'.KeyFile' = go!""
  metrics : c.Metrics' ≠ go!"extensive"
  noTracing : c.EnableDistributedTracing' = false
  walDir : c.WalDir' ≠ go!""
  noDiscovery : c.DiscoveryCfg'.ConfigSpec'.Endpoints'.len = W64 0 ∧ c.DNSCluster' = go!""
  cluster : c.InitialCluster' = types.clusterStr d.es
  entries : ∀ e ∈ d.es, W8 44 ∉ e.1 ∧ W8 61 ∉ e.1 ∧ types.plainPeerURL e.2
  clusterLen : (types.clusterStr d.es).length < 2 ^ 63
  clusterFits : embed.clusterFits d.es
  hasRetention : c.AutoCompactionRetention' ≠ go!""
  retention : (∃ n : Int, internal.strconv.parseInt c.AutoCompactionRetention' 10 0 = .ok n ∧ 0 ≤ sint.Z (W64 n) ∧
      (c.AutoCompactionMode' = go!"revision" ∧ d.ret = W64 n ∨ c.AutoCompactionMode' = go!"periodic" ∧ d.ret = W64 n * W64 3600000000000)) ∨
    0 ≤ sint.Z d.ret ∧ c.AutoCompactionRetention' = time.durationText (sint.nat d.ret)
  tick : c.TickMs' ≠ W64 0
  dirLen : c.Dir'.length < 2 ^ 60
  gate : c.ServerFeatureGate' = fgOf d.g
  gateLen : (go!",".intercalate (featuregate.gateLines d.E)).length < 2 ^ 61
  noLocalAddr : (d.K !! go!"SetMemberLocalAddr").isSome ∧ featuregate.gateValue d.K d.E go!"SetMemberLocalAddr" = false

/-- See the file header. -/
def embed.startedCfg [GooseExts] (d : embed.StartIn) (c : Config) : Config :=
  embed.clientVersions (embed.peerVersions c d.vn d.vx) d.vn d.vx

theorem embed.plainClient_peerVersions [GooseExts] {c : Config} (h : embed.plainClient c) (vn vx : w16) : embed.plainClient (embed.peerVersions c vn vx) :=
  { h with }

/-- See the file header. -/
def embed.serverCfg [GooseExts] (d : embed.StartIn) (c : Config) (im : Bool) (cluster : Loc) : go_etcd_io.etcd.server.v3.config.ServerConfig :=
  embed.srvCfgOf (embed.startedCfg d c) cluster (if im then c.InitialClusterToken' else go!"") d.ret
    (if c.BackendFreelistType' = go!"array" then go!"array" else go!"hashmap") go!""

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.isCfgRefs_started (d : embed.StartIn) (c : Config) (us : embed.CfgURLs) :
    embed.isCfgRefs (GF := GF) (hG := hG) (embed.startedCfg d c) us = embed.isCfgRefs c us := rfl

/-- `NewServer`'s contract at the configuration that `StartEtcd` builds, for the initial cluster it will have (`im`). -/
def embed.serverOk (d : embed.StartIn) (c : Config) (Er : GoInterface → IProp GF) (G : Loc → IProp GF) (rb im : Bool) : IProp GF :=
  iprop(∀ cluster : Loc, embed.isInitialCluster im d.es cluster -∗ embed.newServerOk Er G rb (embed.serverCfg d c im cluster))

/-- **The member's storage, to `StartEtcd`**: the reads of `isMemberInitialized`, and `NewServer` after either answer: with the initial cluster of a
member that has no log, and with none for one that has. -/
def embed.serverAsk (d : embed.StartIn) (c : Config) (Er : GoInterface → IProp GF) (G : Loc → IProp GF) : IProp GF :=
  embed.memberAsk c.logger' c.WalDir' (fun rb => embed.serverOk d c Er G rb true) (embed.serverOk d c Er G true false)

/-- See the file header. -/
def embed.startReady (d : embed.StartIn) (c : Config) (Ap : List _root_.Perennial.net.url.URL → IProp GF)
    (Ac : _root_.Perennial.net.url.URL → IProp GF) (Er : GoInterface → IProp GF) (G : Loc → IProp GF) : IProp GF :=
  iprop("%Hok" ∷ ⌜embed.startCfgOk d c⌝ ∗ "#Hover" ∷ startOver ∗ "#Hrefs" ∷ embed.isCfgRefs c d.us ∗ "#Hlg" ∷ zapLoggerOk c.logger' ∗ "Hmu" ∷ embed.ownLoggerMu c.loggerMu' ∗
    "#Hgate" ∷ featuregate.isGate d.g d.K d.E ∗ "#Hfg" ∷ isFeatureGate c.ServerFeatureGate' ∗
    "Hap" ∷ Ap d.us.listenPeer ∗ "Hac" ∷ Ac d.u ∗ "Hask" ∷ embed.serverAsk d c Er G)

/-- **The running `Etcd`** at `e` with the server `srv`: what `startEtcd` and its goroutines read of it, the right to start more handlers. -/
def embed.etcdStarted (d : embed.StartIn) (c : Config) (e : Loc) (srv : Loc) : IProp GF :=
  iprop(∃ γ : embed.EtcdNames, embed.etcdRunning e (embed.startedCfg d c) d.us γ srv ∗ embed.ownHandlers e γ)

end defs

end EtcdGrove
end Perennial

/-
**What `embed.StartEtcd` starts from** (`server/embed/etcd.go:110`; p2-su-start, 2026-12-25; Lean-first, no Rocq counterpart).

* `StartIn`: the pure data of a start: the configuration's URL lists, its initial cluster, the client's URL, the feature gate, the TLS versions, the
  compaction's retention.
* `startCfgOk d c`: what the configuration `c`'s fields satisfy. **`noMetrics` is a restriction of this proof**: no `--listen-metrics-urls`
  (`serveMetrics` is not verified). The others: one client URL, no TLS, no DNS discovery, no tracing, no debugging handler, a WAL directory of its own.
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

/-- The entry of the initial cluster of a member that discovers the others: its name, at each URL it advertises. -/
def embed.ownEntries [GooseExts] (name : GoString) (ap : List _root_.Perennial.net.url.URL) : List (GoString × GoString) :=
  ap.map fun u => (name, embed.urlStr u)

/-- **Where the initial cluster `d.es` comes from**: with no discovery endpoints it is the text of `InitialCluster`; with some,
it is this member's own entry (`PeerURLsMapAndToken`). -/
def embed.clusterSrc [GooseExts] [GoGlobalContext] (d : embed.StartIn) (c : Config) : Prop :=
  match d.us.endpoints with
  | [] => c.DiscoveryCfg'.ConfigSpec'.Endpoints'.len = W64 0 ∧ c.InitialCluster' = types.clusterStr d.es ∧
      (∀ e ∈ d.es, W8 44 ∉ e.1 ∧ W8 61 ∉ e.1 ∧ types.plainPeerURL e.2) ∧ (types.clusterStr d.es).length < 2 ^ 63
  | _ :: _ => 0 < sint.Z c.DiscoveryCfg'.ConfigSpec'.Endpoints'.len ∧ d.es = embed.ownEntries c.Name' d.us.advertisePeer ∧
      d.us.advertisePeer ≠ [] ∧ ∀ u ∈ d.us.advertisePeer, types.parsedPeerURL (embed.urlStr u) u

/-- The initial cluster's token: `InitialClusterToken`, or the discovery token. -/
def embed.srcToken [GooseExts] (d : embed.StartIn) (c : Config) : GoString :=
  match d.us.endpoints with
  | [] => c.InitialClusterToken'
  | _ :: _ => c.DiscoveryCfg'.Token'

/-- With no discovery. -/
theorem embed.clusterSrc_static [GooseExts] [GoGlobalContext] {d : embed.StartIn} {c : Config} (h : d.us.endpoints = [])
    (h1 : c.DiscoveryCfg'.ConfigSpec'.Endpoints'.len = W64 0) (h2 : c.InitialCluster' = types.clusterStr d.es)
    (h3 : ∀ e ∈ d.es, W8 44 ∉ e.1 ∧ W8 61 ∉ e.1 ∧ types.plainPeerURL e.2) (h4 : (types.clusterStr d.es).length < 2 ^ 63) :
    embed.clusterSrc d c := by
  unfold embed.clusterSrc; rw [h]; exact ⟨h1, h2, h3, h4⟩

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
  noDNS : c.DNSCluster' = go!""
  source : embed.clusterSrc d c
  endpointsLen : (go!",".intercalate d.us.endpoints).length < 2 ^ 61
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

/-- `serverCfg` with the token of the initial cluster's source (`srcToken`); it is `serverCfg` with no discovery endpoints. -/
def embed.serverCfgSrc [GooseExts] (d : embed.StartIn) (c : Config) (im : Bool) (cluster : Loc) : go_etcd_io.etcd.server.v3.config.ServerConfig :=
  { embed.serverCfg d c im cluster with InitialClusterToken' := if im then embed.srcToken d c else go!"" }

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.isCfgRefs_started (d : embed.StartIn) (c : Config) (us : embed.CfgURLs) (eps : List GoString) :
    embed.isCfgRefs (GF := GF) (hG := hG) (embed.startedCfg d c) us eps = embed.isCfgRefs c us eps := rfl

/-- `NewServer`'s contract at the configuration that `StartEtcd` builds, for the initial cluster it will have (`im`). -/
def embed.serverOk (d : embed.StartIn) (c : Config) (Er : GoInterface → IProp GF) (G : Loc → IProp GF) (rb im : Bool) : IProp GF :=
  iprop(∀ cluster : Loc, embed.isInitialCluster im d.es cluster -∗ embed.newServerOk Er G rb (embed.serverCfg d c im cluster))

/-- **The member's storage, to `StartEtcd`**: the reads of `isMemberInitialized`, and `NewServer` after either answer: with the initial cluster of a
member that has no log, and with none for one that has. -/
def embed.serverAsk (d : embed.StartIn) (c : Config) (Er : GoInterface → IProp GF) (G : Loc → IProp GF) : IProp GF :=
  embed.memberAsk c.logger' c.WalDir' (fun rb => embed.serverOk d c Er G rb true) (embed.serverOk d c Er G true false)

/-- `serverOk` at the token of the initial cluster's source (`serverCfgSrc`). -/
def embed.serverOkSrc (d : embed.StartIn) (c : Config) (Er : GoInterface → IProp GF) (G : Loc → IProp GF) (rb im : Bool) : IProp GF :=
  iprop(∀ cluster : Loc, embed.isInitialCluster im d.es cluster -∗ embed.newServerOk Er G rb (embed.serverCfgSrc d c im cluster))

/-- `serverAsk` at the token of the initial cluster's source: what `StartEtcd` takes, with or without discovery. -/
def embed.serverAskSrc (d : embed.StartIn) (c : Config) (Er : GoInterface → IProp GF) (G : Loc → IProp GF) : IProp GF :=
  embed.memberAsk c.logger' c.WalDir' (fun rb => embed.serverOkSrc d c Er G rb true) (embed.serverOkSrc d c Er G true false)

/-- Without discovery endpoints it is `serverAsk`. -/
theorem embed.serverAskSrc_static {d : embed.StartIn} (h : d.us.endpoints = []) (c : Config) (Er : GoInterface → IProp GF) (G : Loc → IProp GF) :
    embed.serverAskSrc (hG := hG) d c Er G = embed.serverAsk d c Er G := by
  have hc : ∀ im cluster, embed.serverCfgSrc d c im cluster = embed.serverCfg d c im cluster := by
    intro im cluster
    unfold embed.serverCfgSrc embed.srcToken; rw [h]; rfl
  unfold embed.serverAskSrc embed.serverAsk embed.serverOkSrc embed.serverOk
  simp only [hc]

/-- See the file header. -/
def embed.startReady (d : embed.StartIn) (c : Config) (Ap : List _root_.Perennial.net.url.URL → IProp GF)
    (Ac : _root_.Perennial.net.url.URL → IProp GF) (Er : GoInterface → IProp GF) (G : Loc → IProp GF) : IProp GF :=
  iprop("%Hok" ∷ ⌜embed.startCfgOk d c⌝ ∗ "#Hover" ∷ startOver ∗ "#Hrefs" ∷ embed.isCfgRefs c d.us d.us.endpoints ∗ "#Hlg" ∷ zapLoggerOk c.logger' ∗ "Hmu" ∷ embed.ownLoggerMu c.loggerMu' ∗
    "#Hgate" ∷ featuregate.isGate d.g d.K d.E ∗ "#Hfg" ∷ isFeatureGate c.ServerFeatureGate' ∗
    "Hap" ∷ Ap d.us.listenPeer ∗ "Hac" ∷ Ac d.u ∗ "Hask" ∷ embed.serverAskSrc d c Er G)

/-- **The running `Etcd`** at `e` with the server `srv`: what `startEtcd` and its goroutines read of it, the right to start more handlers. -/
def embed.etcdStarted (d : embed.StartIn) (c : Config) (e : Loc) (srv : Loc) : IProp GF :=
  iprop(∃ γ : embed.EtcdNames, embed.etcdRunning e (embed.startedCfg d c) d.us γ srv ∗ embed.ownHandlers e γ)

end defs

end EtcdGrove
end Perennial

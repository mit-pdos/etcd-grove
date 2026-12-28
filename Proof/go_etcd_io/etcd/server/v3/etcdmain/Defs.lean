/-
**etcd's command line** (`server/etcdmain/config.go`; real start-up, 2026-12-24; Lean-first, no Rocq counterpart).

`newConfig` makes a `config` whose flag set has embed's flags and its own (`mainBindings`); `parse` sets those of an
argument list and turns the result into an `embed.Config`.

* `MainArg`: a setting `--name=value` of the flags the deployments use, with its value typed; `MainArg.ok`: its flag
  accepts it.
* `MainSt`: what the flags hold: the configuration's fields, the URL texts, `--initial-cluster-state`'s value and the
  features set. `MainArg.apply` is the effect of one setting, `applyArgs` of a list; `mainSt0` the defaults.
* `parsedCfg s r`: the configuration `configFromCmdLine` makes of the state `s`: the fields, and the lists copied from
  the flag values, at the references `r`.
* `ownCmd p f l r s ws`: the `config` at `p` between `newConfig` and `parse`, the settings named `ws` made.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.FlagDefs
public import Proof.time.DurationText
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdmain

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

namespace etcdmain

/-- One setting of the command line (see the file header). -/
inductive MainArg where
  | memberName (s : GoString)
  | dataDir (s : GoString)
  | walDir (s : GoString)
  | initialCluster (s : GoString)
  | token (s : GoString)
  | logLevel (s : GoString)
  | compactionMode (s : GoString)
  | compactionRetention (s : GoString)
  | snapshotCount (n : w64)
  | catchUp (n : w64)
  | quota (n : w64)
  | maxWals (n : w64)
  | corruptCheck (d : w64)
  | downgradeCheck (d : w64)
  | compactHashCheck (d : w64)
  | gateway (b : Bool)
  | listenPeer (s : GoString)
  | advertisePeer (s : GoString)
  | listenClient (s : GoString)
  | advertiseClient (s : GoString)
  | listenMetrics (s : GoString)
  | clusterState (s : GoString)
  | featureGates (s : GoString) (M : GMap GoString Bool)

/-- The flag of a setting. -/
def MainArg.name : MainArg → GoString
  | .memberName _ => go!"name"
  | .dataDir _ => go!"data-dir"
  | .walDir _ => go!"wal-dir"
  | .initialCluster _ => go!"initial-cluster"
  | .token _ => go!"initial-cluster-token"
  | .logLevel _ => go!"log-level"
  | .compactionMode _ => go!"auto-compaction-mode"
  | .compactionRetention _ => go!"auto-compaction-retention"
  | .snapshotCount _ => go!"snapshot-count"
  | .catchUp _ => go!"snapshot-catchup-entries"
  | .quota _ => go!"quota-backend-bytes"
  | .maxWals _ => go!"max-wals"
  | .corruptCheck _ => go!"corrupt-check-time"
  | .downgradeCheck _ => go!"downgrade-check-time"
  | .compactHashCheck _ => go!"compact-hash-check-time"
  | .gateway _ => go!"enable-grpc-gateway"
  | .listenPeer _ => go!"listen-peer-urls"
  | .advertisePeer _ => go!"initial-advertise-peer-urls"
  | .listenClient _ => go!"listen-client-urls"
  | .advertiseClient _ => go!"advertise-client-urls"
  | .listenMetrics _ => go!"listen-metrics-urls"
  | .clusterState _ => go!"initial-cluster-state"
  | .featureGates _ _ => go!"feature-gates"

/-- The value's text. -/
def MainArg.text : MainArg → GoString
  | .memberName s => s
  | .dataDir s => s
  | .walDir s => s
  | .initialCluster s => s
  | .token s => s
  | .logLevel s => s
  | .compactionMode s => s
  | .compactionRetention s => s
  | .snapshotCount n => internal.strconv.fmtUint n (W64 10)
  | .catchUp n => internal.strconv.fmtUint n (W64 10)
  | .quota n => internal.strconv.fmtInt n (W64 10)
  | .maxWals n => internal.strconv.fmtUint n (W64 10)
  | .corruptCheck d => time.durationText (sint.nat d)
  | .downgradeCheck d => time.durationText (sint.nat d)
  | .compactHashCheck d => time.durationText (sint.nat d)
  | .gateway b => if b then go!"true" else go!"false"
  | .listenPeer s => s
  | .advertisePeer s => s
  | .listenClient s => s
  | .advertiseClient s => s
  | .listenMetrics s => s
  | .clusterState s => s
  | .featureGates s _ => s

/-- The setting as `Parse` takes it: `--name=value`. -/
def MainArg.pair (a : MainArg) : GoString × GoString := (a.name, a.text)

/-- **The flag accepts the value**: one plain URL; a duration or a quota that is not negative; a cluster state etcd knows;
features the server has, given values it can set, neither `AllAlpha` nor `AllBeta`. -/
def MainArg.ok [GooseExts] : MainArg → Prop
  | .corruptCheck d | .downgradeCheck d | .compactHashCheck d | .quota d => 0 ≤ sint.Z d
  | .listenPeer s | .advertisePeer s | .listenClient s | .advertiseClient s | .listenMetrics s => types.plainPeerURL s
  | .clusterState s => s = go!"new" ∨ s = go!"existing"
  | .featureGates s M => s.length < 2 ^ 63 - 1 ∧ featuregate.parseGates s = some M ∧
      featuregate.setOk serverGateKnown M ∧ featuregate.noSpecials M
  | _ => True

/-- What the flags hold (see the file header). -/
structure MainSt [GooseExts] where
  cfg : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config
  vals : embed.FlagVals := {}
  cluster : GoString := go!"new"
  gates : GMap GoString Bool := ∅

/-- The effect of a setting. -/
def MainArg.apply [GooseExts] (s : MainSt) : MainArg → MainSt
  | .memberName x => { s with cfg := { s.cfg with Name' := x } }
  | .dataDir x => { s with cfg := { s.cfg with Dir' := x } }
  | .walDir x => { s with cfg := { s.cfg with WalDir' := x } }
  | .initialCluster x => { s with cfg := { s.cfg with InitialCluster' := x } }
  | .token x => { s with cfg := { s.cfg with InitialClusterToken' := x } }
  | .logLevel x => { s with cfg := { s.cfg with LogLevel' := x } }
  | .compactionMode x => { s with cfg := { s.cfg with AutoCompactionMode' := x } }
  | .compactionRetention x => { s with cfg := { s.cfg with AutoCompactionRetention' := x } }
  | .snapshotCount x => { s with cfg := { s.cfg with SnapshotCount' := x } }
  | .catchUp x => { s with cfg := { s.cfg with SnapshotCatchUpEntries' := x } }
  | .quota x => { s with cfg := { s.cfg with QuotaBackendBytes' := x } }
  | .maxWals x => { s with cfg := { s.cfg with MaxWalFiles' := x } }
  | .corruptCheck x => { s with cfg := { s.cfg with CorruptCheckTime' := x } }
  | .downgradeCheck x => { s with cfg := { s.cfg with DowngradeCheckTime' := x } }
  | .compactHashCheck x => { s with cfg := { s.cfg with CompactHashCheckTime' := x } }
  | .gateway b => { s with cfg := { s.cfg with EnableGRPCGateway' := b } }
  | .listenPeer x => { s with vals := { s.vals with listenPeer := x } }
  | .advertisePeer x => { s with vals := { s.vals with advertisePeer := x } }
  | .listenClient x => { s with vals := { s.vals with listenClient := x } }
  | .advertiseClient x => { s with vals := { s.vals with advertiseClient := x } }
  | .listenMetrics x => { s with vals := { s.vals with listenMetrics := x } }
  | .clusterState x => { s with cluster := x }
  | .featureGates _ M => { s with gates := featuregate.setGates serverGateKnown s.gates M }

/-- The effect of the settings `args`, in order. -/
def applyArgs [GooseExts] (s : MainSt) (args : List MainArg) : MainSt := args.foldl MainArg.apply s

/-- The defaults, for the configuration `NewConfig` made. -/
def mainSt0 [GooseExts] [GoGlobalContext] (r : embed.CfgRefs) (lvl : GoString) : MainSt := { cfg := embed.defaultCfg r lvl }

/-- **The configuration read from the flags** (see the file header), before `Validate`. -/
def parsedCfg [GooseExts] (s : MainSt) (r : embed.ParsedRefs) : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config :=
  { s.cfg with
      ListenPeerUrls' := r.listenPeer
      AdvertisePeerUrls' := r.advertisePeer
      ListenClientUrls' := r.listenClient
      ListenClientHttpUrls' := r.listenClientHttp
      AdvertiseClientUrls' := r.advertiseClient
      ListenMetricsUrls' := r.listenMetrics
      DiscoveryCfg' := { s.cfg.DiscoveryCfg' with
        ConfigSpec' := { s.cfg.DiscoveryCfg'.ConfigSpec' with Endpoints' := r.endpoints } }
      CORS' := r.cors
      HostWhitelist' := r.hosts
      ClientTLSInfo' := { s.cfg.ClientTLSInfo' with AllowedHostnames' := r.clientHostnames }
      PeerTLSInfo' := { s.cfg.PeerTLSInfo' with AllowedCNs' := r.peerCNs, AllowedHostnames' := r.peerHostnames }
      CipherSuites' := r.cipherSuites
      MaxConcurrentStreams' := W32 4294967295
      LogOutputs' := r.logOutputs
      ClusterState' := s.cluster }

/-- `r` has the references `NewConfig` made (`r0`) that the parsing keeps. -/
def keepsRefs (r0 : embed.CfgRefs) (r : embed.ParsedRefs) : Prop :=
  r.flagsSet = r0.flagsSet ∧ r.loggerMu = r0.loggerMu ∧ r.secure = r0.secure ∧ r.auth = r0.auth ∧ r.gate = r0.gate

/-- The names etcd accepts and ignores (`config.go`'s `ignored`). -/
def ignoredNames : List GoString :=
  [go!"cluster-active-size", go!"cluster-remove-delay", go!"cluster-sync-interval", go!"config", go!"force", go!"max-result-buffer", go!"max-retry-attempts", go!"peer-heartbeat-interval", go!"peer-election-timeout", go!"retry-interval", go!"snapshot", go!"v", go!"vv", go!"test.coverprofile", go!"test.outputdir"]

/-- The values the flags of `etcdmain`'s own are bound to. -/
structure MainLocs where
  clusterState : Loc
  fallback : Loc
  ignored : List Loc

/-- The names of `etcdmain`'s flags, in the order of registration. -/
def mainNames : List GoString :=
  embed.flagNames ++ ([go!"config-file", go!"discovery-fallback", go!"initial-cluster-state", go!"version"] ++ ignoredNames)

/-- **The flags of `etcdmain`'s `config`** at `p`, in the order of registration. -/
def mainBindings [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] (p : Loc) (r : embed.CfgRefs)
    (l : embed.FlagLocs) (m : MainLocs) : flag.Bindings :=
  embed.flagBindings (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p) r.secure r.auth r.gate l ++
    ([(go!"config-file", flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"configFile" p)),
      (go!"discovery-fallback", flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue.ty m.fallback),
      (go!"initial-cluster-state", flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue.ty m.clusterState),
      (go!"version", flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"printVersion" p))] ++
     List.zipWith (fun n q => (n, flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.IgnoredFlag.ty q)) ignoredNames m.ignored)

theorem mainNames_ok : flag.bindingsOk mainNames := by
  unfold flag.bindingsOk flag.nameOk
  constructor <;> decide +kernel

/-- Every setting's flag is registered. -/
theorem MainArg.name_mem (a : MainArg) : a.name ∈ mainNames := by
  cases a <;> (simp only [MainArg.name]; decide +kernel)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **What the command line's functions read of `etcdmain`'s package variables** (persistent; nothing writes them after
the initializer): the ignored names and the two values of `--discovery-fallback`. -/
def varsInit : IProp GF :=
  iprop((∃ sl : GoSlice, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.ignored ↦□ sl ∗ sl ↦*□ ignoredNames) ∗
    globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.fallbackFlagExit ↦□ go!"exit" ∗ globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.fallbackFlagProxy ↦□ go!"proxy")

instance varsInit_persistent : Persistent (varsInit (GF := GF)) := by
  unfold varsInit; infer_instance

/-- **What the settings change** of the `config` at `p`: the configuration, the values the flags are bound to and
the feature gate. -/
def ownMainSt (p : Loc) (gate : Loc) (l : embed.FlagLocs) (m : MainLocs) (s : MainSt) : IProp GF :=
  iprop("Hec" ∷ (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p) ↦ s.cfg ∗ "Hvals" ∷ embed.ownFlagVals l s.vals ∗
    "Hcluster" ∷ flags.ownSelective m.clusterState [go!"new", go!"existing"] s.cluster ∗
    "Hgate" ∷ featuregate.ownGateAt gate true serverGateKnown s.gates)

/-- The rest of the `config` at `p` (`newConfig`'s; only `parse` reads it). -/
def ownMainRest (p f : Loc) (m : MainLocs) (r : embed.CfgRefs) : IProp GF :=
  iprop("Hcf" ∷ (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"cf" p) ↦ (_root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.configFlags.mk f m.clusterState m.fallback) ∗
    "HconfigFile" ∷ (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"configFile" p) ↦ (go!"" : GoString) ∗
    "HprintVersion" ∷ (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"printVersion" p) ↦ false ∗
    "Hfallback" ∷ flags.ownSelective m.fallback [go!"exit", go!"proxy"] go!"exit" ∗
    "HflagsSet" ∷ r.flagsSet ↦$ (∅ : GMap GoString Bool) ∗
    "HloggerMu" ∷ r.loggerMu ↦ (zeroValDef : _root_.Perennial.sync.RWMutex) ∗
    "#HgateEnv" ∷ featuregate.gateEnv r.gate)

/-- **The `config` at `p`** (exclusive; see the file header). -/
def ownCmd (p f : Loc) (l : embed.FlagLocs) (m : MainLocs) (r : embed.CfgRefs) (s : MainSt) (ws : List GoString) :
    IProp GF :=
  iprop("Hst" ∷ ownMainSt p r.gate l m s ∗ "Hrest" ∷ ownMainRest p f m r ∗
    "Hflags" ∷ flag.flagsBound f (mainBindings p r l m) ws ∗ "%Hign" ∷ ⌜m.ignored.length = ignoredNames.length⌝)

/-- **The lists a parsed configuration refers to**, the URL flags having the texts `v`. -/
def ownParsed (r : embed.ParsedRefs) (v : embed.FlagVals) : IProp GF :=
  iprop("PlistenPeer" ∷ r.listenPeer ↦* (embed.urlsSt v.listenPeer).urls ∗
    "PlistenClient" ∷ r.listenClient ↦* (embed.urlsSt v.listenClient).urls ∗
    "PlistenClientHttp" ∷ r.listenClientHttp ↦* (embed.urlsSt v.listenClientHttp).urls ∗
    "PlistenMetrics" ∷ r.listenMetrics ↦* (embed.urlsSt v.listenMetrics).urls ∗
    "PadvertisePeer" ∷ r.advertisePeer ↦* (embed.urlsSt v.advertisePeer).urls ∗
    "PadvertiseClient" ∷ r.advertiseClient ↦* (embed.urlsSt v.advertiseClient).urls ∗
    "Pendpoints" ∷ r.endpoints ↦* ([] : List GoString) ∗
    "PcipherSuites" ∷ r.cipherSuites ↦* ([] : List GoString) ∗
    "PclientHostnames" ∷ r.clientHostnames ↦* ([] : List GoString) ∗
    "PpeerCNs" ∷ r.peerCNs ↦* ([] : List GoString) ∗
    "PpeerHostnames" ∷ r.peerHostnames ↦* ([] : List GoString) ∗
    "Pcors" ∷ flags.ownKeys r.cors [go!"*"] ∗ "Phosts" ∷ flags.ownKeys r.hosts [go!"*"])

end defs

end etcdmain

end EtcdGrove
end Perennial

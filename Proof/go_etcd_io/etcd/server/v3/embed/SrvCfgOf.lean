/-
**`StartEtcd`'s server configuration and initial cluster** (`server/embed/etcd.go:152-258`; p2-su-start, 2026-12-25; Lean-first, no Rocq counterpart).

* `srvCfgOf e urlsmap token retention freelist la`: the literal `srvcfg`, after `srvcfg.PeerTLSInfo.LocalAddr = srvcfg.LocalAddress`.
* `isInitialCluster im es cluster token`: `urlsmap` as `StartEtcd` sets it: with `im`, `PeerURLsMapAndToken`'s map of the entries `es`, else nil.
* `clusterFits es`: that map's text is short enough for `URLsMap.String` (`strings.Join`'s bound).
-/
module

public import Code.go_etcd_io.etcd.server.v3.embed
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.ClusterStr
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLsMap__String
public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- **The configuration `embed.StartEtcd` gives `NewServer`** (`server/embed/etcd.go`, the literal `srvcfg` and the line
`srvcfg.PeerTLSInfo.LocalAddr = srvcfg.LocalAddress`), of the validated configuration `e`: `urlsmap` and `token` are
`PeerURLsMapAndToken`'s, or nil and empty when the member is initialized; `retention` is `parseCompactionRetention`'s,
`freelist` `parseBackendFreelistType`'s, `la` `InferLocalAddr`'s. `StartEtcd` sets no other field (`BootstrapTimeout`,
`InitialCorruptCheck`, `LeaseCheckpointInterval`, `LeasePromoteExtension`, and `TracerOptions` without tracing). -/
def embed.srvCfgOf [GooseExts] (e : go_etcd_io.etcd.server.v3.embed.Config) (urlsmap : Loc) (token : GoString) (retention : w64)
    (freelist la : GoString) : go_etcd_io.etcd.server.v3.config.ServerConfig :=
  { (zeroValDef : go_etcd_io.etcd.server.v3.config.ServerConfig) with
      Name' := e.Name'
      ClientURLs' := e.AdvertiseClientUrls'
      PeerURLs' := e.AdvertisePeerUrls'
      DataDir' := e.Dir'
      DedicatedWALDir' := e.WalDir'
      SnapshotCount' := e.SnapshotCount'
      SnapshotCatchUpEntries' := e.SnapshotCatchUpEntries'
      MaxWALFiles' := e.MaxWalFiles'
      InitialPeerURLsMap' := urlsmap
      InitialClusterToken' := token
      DiscoveryCfg' := e.DiscoveryCfg'
      NewCluster' := decide (e.ClusterState' = go!"new")
      PeerTLSInfo' := { e.PeerTLSInfo' with LocalAddr' := la }
      TickMs' := e.TickMs'
      ElectionTicks' := e.ElectionMs' / e.TickMs'
      InitialElectionTickAdvance' := e.InitialElectionTickAdvance'
      AutoCompactionRetention' := retention
      AutoCompactionMode' := e.AutoCompactionMode'
      QuotaBackendBytes' := e.QuotaBackendBytes'
      BackendBatchLimit' := e.BackendBatchLimit'
      BackendFreelistType' := freelist
      BackendBatchInterval' := e.BackendBatchInterval'
      MaxTxnOps' := e.MaxTxnOps'
      MaxRequestBytes' := e.MaxRequestBytes'
      MaxConcurrentStreams' := e.MaxConcurrentStreams'
      SocketOpts' := e.SocketOpts'
      StrictReconfigCheck' := e.StrictReconfigCheck'
      ClientCertAuthEnabled' := e.ClientTLSInfo'.ClientCertAuth'
      AuthToken' := e.AuthToken'
      BcryptCost' := e.BcryptCost'
      TokenTTL' := e.AuthTokenTTL'
      CORS' := e.CORS'
      HostWhitelist' := e.HostWhitelist'
      CorruptCheckTime' := e.CorruptCheckTime'
      CompactHashCheckTime' := e.CompactHashCheckTime'
      PreVote' := e.PreVote'
      Logger' := e.logger'
      ForceNewCluster' := e.ForceNewCluster'
      EnableGRPCGateway' := e.EnableGRPCGateway'
      EnableDistributedTracing' := e.EnableDistributedTracing'
      UnsafeNoFsync' := e.UnsafeNoFsync'
      CompactionBatchLimit' := e.CompactionBatchLimit'
      CompactionSleepInterval' := e.CompactionSleepInterval'
      WatchProgressNotifyInterval' := e.WatchProgressNotifyInterval'
      DowngradeCheckTime' := e.DowngradeCheckTime'
      WarningApplyDuration' := e.WarningApplyDuration'
      WarningUnaryRequestDuration' := e.WarningUnaryRequestDuration'
      MemoryMlock' := e.MemoryMlock'
      BootstrapDefragThresholdMegabytes' := e.BootstrapDefragThresholdMegabytes'
      MaxLearners' := e.MaxLearners'
      LocalAddress' := la
      ServerFeatureGate' := e.ServerFeatureGate'
      Metrics' := e.Metrics' }

/-- The initial cluster's map `M`, with the URLs `urls`, is that of the entries `es` (`PeerURLsMapAndToken`'s post). -/
def embed.clusterMapOf [GooseExts] [GoGlobalContext] (es : List (GoString × GoString)) (M : GMap GoString GoSlice)
    (urls : GoString → List _root_.Perennial.net.url.URL) : Prop :=
  (∀ n, (M.lookup n).isSome ↔ n ∈ es.map (·.1)) ∧ ∀ n, (M.lookup n).isSome →
    (urls n).length = (types.urlsAt es n).length ∧ ∀ u ∈ urls n, ∃ s ∈ types.urlsAt es n, types.parsedPeerURL s u

/-- See the file header. -/
def embed.clusterFits [GooseExts] [GoGlobalContext] (es : List (GoString × GoString)) : Prop :=
  ∀ (M : GMap GoString GoSlice) (urls : GoString → List _root_.Perennial.net.url.URL), embed.clusterMapOf es M urls →
    (M.domList.map (fun k => (urls k).length)).sum ≤ 2 ^ 62 ∧ types.urlsMapStrLen M urls < 2 ^ 61

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header (persistent). -/
def embed.isInitialCluster (im : Bool) (es : List (GoString × GoString)) (cluster : Loc) : IProp GF :=
  if im then
    iprop(∃ (M : GMap GoString GoSlice) (urls : GoString → List _root_.Perennial.net.url.URL), ⌜embed.clusterMapOf es M urls⌝ ∗
      cluster ↦$□ M ∗ [∗map] n ↦ sl ∈ M, sl ↦*□ urls n)
  else iprop(⌜cluster = null⌝)

instance embed.isInitialCluster_persistent (im : Bool) (es : List (GoString × GoString)) (cluster : Loc) :
    Persistent (embed.isInitialCluster (GF := GF) im es cluster) := by
  unfold embed.isInitialCluster; cases im <;> infer_instance

end defs

end EtcdGrove
end Perennial

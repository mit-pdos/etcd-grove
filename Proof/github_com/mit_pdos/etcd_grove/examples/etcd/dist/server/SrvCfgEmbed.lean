/-
**`embed.StartEtcd`'s conversion of its configuration to the server's** (`p2-su-mlaw`, 2026-12-24): `embedSrvCfg`, and that of
the configuration etcd's main builds from `Args(c)` it is a server configuration of the member `c` (`memberCfgAt`, `SrvCfg.lean`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.EmbedCfg
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.SrvCfg

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open github_com.mit_pdos.etcd_grove.examples.etcd.dist etcdstart
open _root_.Perennial.go_etcd_io.etcd.client.pkg.v3 _root_.Perennial.EtcdGrove.go_etcd_io.etcd.client.pkg.v3

section embed
variable [GooseExts] [GoGlobalContext]

/-- **The configuration `embed.StartEtcd` gives `NewServer`** (`server/embed/etcd.go`, the literal `srvcfg` and the line
`srvcfg.PeerTLSInfo.LocalAddr = srvcfg.LocalAddress`), of the validated configuration `e`: `urlsmap` and `token` are
`PeerURLsMapAndToken`'s, or nil and empty when the member is initialized; `retention` is `parseCompactionRetention`'s,
`freelist` `parseBackendFreelistType`'s, `la` `InferLocalAddr`'s. `StartEtcd` sets no other field (`BootstrapTimeout`,
`InitialCorruptCheck`, `LeaseCheckpointInterval`, `LeasePromoteExtension`, and `TracerOptions` without tracing). -/
def embedSrvCfg (e : go_etcd_io.etcd.server.v3.embed.Config) (urlsmap : Loc) (token : GoString) (retention : w64)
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

/-- The free fields as `StartEtcd` sets them, from the validated configuration `e`. -/
def SrvCfgOpts.ofEmbed (e : go_etcd_io.etcd.server.v3.embed.Config) (freelist : GoString) : SrvCfgOpts :=
  { preVote := e.PreVote', initialElectionTickAdvance := e.InitialElectionTickAdvance'
    strictReconfigCheck := e.StrictReconfigCheck', initialCorruptCheck := false
    maxConcurrentStreams := e.MaxConcurrentStreams', bcryptCost := e.BcryptCost', maxLearners := e.MaxLearners'
    cors := e.CORS', hostWhitelist := e.HostWhitelist', discovery := e.DiscoveryCfg', freelist := freelist
    warningApply := e.WarningApplyDuration', warningUnary := e.WarningUnaryRequestDuration'
    compactHashCheckTime := e.CompactHashCheckTime', compactorMode := e.AutoCompactionMode', metrics := e.Metrics'
    peerTLS := { e.PeerTLSInfo' with LocalAddr' := go!"" } }

/-- **`StartEtcd`'s configuration is one of them**, field by field: of `embedCfg c ps r` after `Validate` (which sets the
logging fields only, `embed.sameButLogging`) with the gate `fg`, the retention parsed (`embedCfg_retention`) and no local address
(`InferLocalAddr`, its gate off). -/
theorem embedSrvCfg_at (c : server.Config) (ps : List server.Peer) (r : ParsedRefs) (fg : GoInterface)
    (e : go_etcd_io.etcd.server.v3.embed.Config)
    (he : embed.sameButLogging { embedCfg c ps r with ServerFeatureGate' := fg } e) (urlsmap : Loc) (token freelist : GoString) :
    embedSrvCfg e urlsmap token c.Retention' freelist go!"" =
      memberCfgAt c e.logger' (.ofEmbed e freelist) urlsmap token r.advertisePeer r.advertiseClient fg := by
  have hw : (embedCfg c ps r).WalDir' = go!"/tmp/etcd-grove-wal/" ++ c.Name' ++ go!".etcd" ++ go!"/wal" := by
    change go!"/tmp/etcd-grove-wal/" ++ c.Name' ++ go!".etcd/wal" = _
    rw [List.append_assoc _ _ go!"/wal"]; rfl
  have ht : (embedCfg c ps r).ElectionMs' / (embedCfg c ps r).TickMs' = W64 10 := by
    change W64 1000 / W64 100 = W64 10; decide
  unfold embed.sameButLogging at he
  rw [he]
  unfold embedSrvCfg memberCfgAt memberCfg SrvCfgOpts.ofEmbed
  simp only [hw, ht]
  rfl

theorem SrvCfgOpts.ofEmbed_ok (c : server.Config) (ps : List server.Peer) (r : ParsedRefs) (fg : GoInterface)
    (e : go_etcd_io.etcd.server.v3.embed.Config)
    (he : embed.sameButLogging { embedCfg c ps r with ServerFeatureGate' := fg } e) (freelist : GoString)
    (hep : r.endpoints.len = W64 0) : (SrvCfgOpts.ofEmbed e freelist).Ok c := by
  unfold embed.sameButLogging at he
  rw [he]
  refine ⟨hep, ⟨rfl, rfl⟩, fun h => ?_⟩
  change (if c.Retention' = W64 0 then go!"periodic" else c.CompactorMode') = c.CompactorMode'
  exact ite_eq_right h

end embed

end etcd_dist
end EtcdGrove
end Perennial

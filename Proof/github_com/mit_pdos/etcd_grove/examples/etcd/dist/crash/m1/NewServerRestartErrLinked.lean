/- Lean-first. **`NewServer`'s error at a member's restart can be read** (p2-su-err, 2026-12-24; ledger "NewServer's error at
a restart can be read"): `NewServer.wp_proofRCoreGuardedErr` at `errReadable`, every callee linked, and the bootstrap
contract it takes, from the member's disk. The counterpart of `NewServerFreshErrLinked.lean`. The one hypothesis on Go code
is `transport.NewTimeoutTransport.specReadable`. Linking tier. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartCoreGuardedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartImagePreLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootErrLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.etcdserver.cindex etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)

section callees
open _root_.Perennial.go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

/-- `finalizePreH_linked` with its error (`ValidateMaxLearnerConfig`'s) readable. -/
theorem finalizePreH_linkedRd : finalizePreHSpecErr errReadable (GF := GF) (hG := hG) :=
  etcdserver.bootstrappedCluster.Finalize.wp_proofPreHErr errReadable schema.wp_NewMembershipBackend membership.RaftCluster.wp_SetBackendFresh
    membership.RaftCluster.wp_Members membership.wp_ValidateMaxLearnerConfigRd membership.RaftCluster.wp_IsIDRemoved
    membership.RaftCluster.wp_RecoverFolded membership.RaftCluster.wp_Version bootstrappedCluster.wp_databaseFileMissing

/-- `walkR.callees_linked` with the errors readable, from the row not settled. -/
theorem walkR.callees_linkedRd [MemStorReg GF]
    (hNTT : transport.NewTimeoutTransport.specReadable (GF := GF) (hG := hG)) :
    walkR.calleesErr transport.tlsNone errReadable errReadable (GF := GF) (hG := hG) := by
  have h := walkR.callees_linked (GF := GF) (hG := hG)
  exact { h.toErr with
    hNRT := rafthttp.wp_NewRoundTripperRd hNTT
    hWith := fun cfg Q hProbe =>
      bootstrapClusterWithWAL.wp_proofRunErr errReadable errReadable cfg Q config.ServerConfig.wp_MemberDir hProbe
        (fun sl inner => fmt.wp_ErrorfWrapRd go!"cannot write to member directory: " sl inner (by decide) (by decide))
        config.ServerConfig.wp_ShouldDiscover config.ServerConfig.wp_WALDir zap.wp_String zap.Logger.wp_Warn
        membership.wp_WithMaxLearners membership.wp_NewCluster membership.RaftCluster.wp_MembersOwned
        membership.wp_ValidateMaxLearnerConfigRd membership.RaftCluster.wp_SetID
    hClus := bootstrapCluster.wp_proofRunErr errReadable
    hWrap := fmt.wp_ErrorfWrapRd }

end callees

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
open WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

/-- **The bootstrap contract of a member's restart, its error readable**, from the member's disk: what
`newServerRestart_guarded_readable` takes as its `Hboot`. -/
theorem restart_linkedPreH_readable [π : NetProtoGS] (L : GooseLocalGS etcdDistGF) (a : Inputs) {lm : lease.Mode}
    (Hd : d.WellFormed) (hs : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm) (hlx : leaseModeOk d lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (hso : storage.snapOpensOk)
    (hNTT : transport.NewTimeoutTransport.specReadable (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) :
    imgRestartPreH.lawErr transport.tlsNone (errReadable (hG := ⟨G, atCtx L⟩)) L (member c d bl i (pinInputs a)) (seams G π bl c d i) c d i
      (fun γA ρw L γw γd γf => memberRestartSeam c d bl i π a L γw γd γf γA ρw) (memberRestartInst c d bl i) lm := by
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  exact restart_linkedPreH_lxErr c d bl i (errReadable (hG := ⟨G, atCtx L⟩)) (errReadable (hG := ⟨G, atCtx L⟩)) transport.tlsNone L a Hd hs hlx
    hprefix hb hso
    (fun r => by
      letI : MemStorReg etcdDistGF := ⟨r⟩
      exact walkR.callees_linkedRd (hG := ⟨G, atCtx L⟩) hNTT)
    (finalizePreH_linkedRd (hG := ⟨G, atCtx L⟩))
    (walfs.fileutil.wp_TouchDirAllErr (hG := (⟨G, atCtx L⟩ : HeapGS .hasLC etcdDistGF)) errReadable)
    (by intros; exact walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_IsDirWriteableErr (hG := ⟨G, atCtx L⟩) errReadable)
    (srvWalVSE_linkedRd (hG := ⟨G, atCtx L⟩)) (schema.wp_ValidateRd (hG := ⟨G, atCtx L⟩))

/-- **A restart's `NewServer` returns an error that can be read, or the served server**: `coreGuarded` at `errReadable`. The
bootstrap contract is `restart_linkedPreH_readable`'s; the ticket evidence is the caller's, as in `coreGuarded`. -/
theorem newServerRestart_guarded_readable (L : GooseLocalGS etcdDistGF)
    (hNTT : transport.NewTimeoutTransport.specReadable (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    NewServer.specRCoreGuardedErr transport.tlsNone errReadable (GF := etcdDistGF) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  exact NewServer.wp_proofRCoreGuardedErr transport.tlsNone errReadable zap.Logger.wp_Error zap.wp_Error zap.Logger.wp_Info zap.Logger.wp_Warn
    v2stats.wp_NewServerStats membership.RaftCluster.wp_String v2stats.wp_NewLeaderStats types.ID.wp_String
    srvApi_wp_Ready srvApi_wp_Advance srvApi_wp_Stop srvApi_wp_Tick srvApi_wp_ReadIndex types.URLs.wp_StringSlice
    idutil.wp_NewGenerator notify.wp_NewNotifier wp_addFeatureGateMetrics prometheus.GaugeVec.wp_With
    membership.RaftCluster.wp_SetVersionChangedNotifier EtcdServer.wp_Logger config.ServerConfig.wp_ReqTimeout
    EtcdServer.wp_FeatureEnabled time.Duration.wp_Seconds math.wp_Ceil lease.wp_NewLessorAt srv_auth_tp_onHRd
    srv_uber_kit_on mvcc.api.mvccApi_New_wp_proof mvcc.api.mvccApi_persistent_law_holds
    mvcc.api.mvccApi_mvccState_reachable_law_holds mvcc.api.mvccApi_shapes_law
    mvcc.api.mvccApi_mvccImage_fresh_law_holds mvcc.api.mvccApi_etcdStorage_openM_law_holds
    mvcc.api.mvccApi_backendRestM_open_law_holds mvcc.api.mvccApi_mvccReaders_split_law_holds
    mvcc.api.mvccApi_mvccRevTok_of_law_holds mvcc.api.mvccApi_mvccRevTok_persistent_law_holds
    mvcc.api.mvccApi_mvccClosed_rest_law_holds mvcc.api.mvccApi_mvccStorageFor_rest_law_holds wp_newCorruptionChecker
    (fun _ => mvcc.api.watchableStore.HashStorage.wp_linked_answerH) schema.wp_NewAuthBackend v3compactor.wp_New
    EtcdServer.wp_restoreAlarmsObs EtcdServer.wp_NewUberApplier
    (fun gBoot => wp_postlock_savedQ_ci gBoot (1 : Qp).half.half
      consistentIndex.wp_ConsistentApplyingIndex consistentIndex.wp_UnsafeConsistentIndex
      consistentIndex.wp_SetConsistentIndex)
    EtcdServer.wp_loadLeaseClaim backend.backend.wp_SetTxPostLockInsideApplyHook config.ServerConfig.wp_PeerDialTimeout
    membership.RaftCluster.wp_ID membership.RaftCluster.wp_Version (rafthttp.Transport.wp_StartRd hNTT)
    rafthttp.Transport.wp_AddRemote rafthttp.Transport.wp_AddPeer rafthttp.peer.wp_stop rafthttp.remote.wp_stop
    mvcc.api.mvccApi_watchableStore_Close_wp_api schema.bucket.wp_ID schema.bucket.wp_Name
    schema.bucket.wp_IsSafeRangeBucket lease.lessor.wp_GetLease lease.lessor.wp_Attach lease.lessor.wp_Detach
    lease.lessor.wp_SetRangeDeleter lease.lessor.wp_Lookup lease.lessor.wp_GrantDomain lease.lessor.wp_Checkpoint
    lease.Lease.wp_TTL lease.lessor.wp_Promote lease.lessor.wp_Demote lease.lessor.wp_ExpiredLeasesC
    backend.backend.wp_ConcurrentReadTx backend.backend.wp_ReadTx backend.backend.wp_BatchTx
    backend.backend.wp_ForceCommit backend.backend.wp_Size backend.backend.wp_SizeInUse
    backend.concurrentReadTx.wp_RLock backend.concurrentReadTx.wp_RUnlock backend.concurrentReadTx.wp_UnsafeRange
    backend.readTx.wp_RLock backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
    backend.batchTxBuffered.wp_LockInsideApply backend.batchTxBuffered.wp_LockOutsideApply
    backend.batchTxBuffered.wp_UnsafeSeqPut backend.batchTxBuffered.wp_Unlock backend.batchTxBuffered.wp_UnsafeRange
    backend.batchTxBuffered.wp_UnsafeCreateBucket srvApi_wp_Propose EtcdServer.wp_MemberID EtcdServer.wp_Leader
    EtcdServer.wp_Term EtcdServer.wp_ForceSnapshot consistentIndex.wp_ConsistentIndex EtcdServer.wp_ClusterVersion
    srvApi_wp_MemSnapshot srvApi_wp_ApplyConfChange srvApi_wp_MemInitialState srvApi_wp_MemLastIndex
    srvApi_wp_MemFirstIndex srvApi_wp_MemTerm srvApi_wp_MemEntries srvApi_wp_Step srvApi_wp_ReportUnreachable
    srvApi_wp_ReportSnapshot EtcdServer.wp_Process EtcdServer.wp_IsIDRemoved EtcdServer.wp_ReportUnreachable
    EtcdServer.wp_ReportSnapshot backend.batchTxBuffered.wp_UnsafeDelete lease.lessor.wp_RevokeDomain
    v3alarm.AlarmStore.wp_Get bootstrappedServer.wp_CloseTag EtcdServer.wp_Compact wp_clusterRestLaw
    membership.RaftCluster.wp_MembersMem

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel

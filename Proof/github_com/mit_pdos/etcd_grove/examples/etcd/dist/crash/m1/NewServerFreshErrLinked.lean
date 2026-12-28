/- Lean-first. **`NewServer`'s error at a member's first start can be read** (p2-su-err, 2026-12-24; ledger "NewServer's
error can be read"): `NewServer.wp_proofFreshGuardedErr` at `errReadable`, every callee linked. A main that calls `NewServer`
may take the error's `Error()`, walk it with `errors.AsType` and log it with `zap.Error` (`Spec/errors/ErrReadable.lean`).
The one hypothesis on Go code is `transport.NewTimeoutTransport.specReadable` (proved:
`transport.NewTimeoutTransport.wp_proofReadable`), at the member's peer `TLSInfo` (`transport.tlsNone`). Linking tier. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshLawGuardedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.BootFreshWriterErrLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04

open go_etcd_io.etcd.server.v3.etcdserver.cindex WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- **A first start's `NewServer` returns an error that can be read, or the served server.** -/
theorem newServerFresh_guarded_readable [π : NetProtoGS] (a : Inputs)
    (hcw : ∀ L γw γf h, a.codeWF L γw γf h =
      codeWFL (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd L γw γf h)
    (L₀ : GooseLocalGS etcdDistGF)
    (ht : @ThreadGS.threadBound etcdDistGF L₀.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hNTT : transport.NewTimeoutTransport.specReadable (GF := etcdDistGF) (hG := ⟨G, atCtx L₀⟩)) :
    NewServer.specFreshGuardedErr transport.tlsNone (errReadable (hG := ⟨G, atCtx L₀⟩)) c d bl i a L₀
      (member c d bl i (pinInputs a)) (memberSdL (G := G) (memberDataNU c d bl i).γsd) := by
  let R := member c d bl i (pinInputs a)
  let pB : BackendPU etcdDistGF := ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩
  let X := extra c d bl i (pinInputs a)
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L₀⟩
  have hLend := facadeI_codeRLend_at c d bl i (image c d bl) pB (W64 0) X R (atCtx L₀) rfl
  exact Perennial.EtcdGrove.NewServer.wp_proofFreshGuardedErr (G := G) (π := π) transport.tlsNone (errReadable (hG := ⟨G, atCtx L₀⟩))
    c d bl i a hcw L₀ ht hb errAny_errReadable
    (fun lw γil γkv => fresh_callWriterRd c d bl i (pinInputs a) lw γil γkv (atCtx L₀) rfl ht hb hNTT)
    zap.Logger.wp_Error zap.wp_Error zap.Logger.wp_Info zap.Logger.wp_Warn
    v2stats.wp_NewServerStats membership.RaftCluster.wp_String v2stats.wp_NewLeaderStats
    types.ID.wp_String bootstrappedRaft.wp_newRaftNode srvApi_wp_Ready srvApi_wp_Advance
    srvApi_wp_Stop srvApi_wp_Tick srvApi_wp_ReadIndex types.URLs.wp_StringSlice
    idutil.wp_NewGenerator notify.wp_NewNotifier wp_addFeatureGateMetrics
    prometheus.GaugeVec.wp_With membership.RaftCluster.wp_SetVersionChangedNotifier
    EtcdServer.wp_Logger config.ServerConfig.wp_ReqTimeout EtcdServer.wp_FeatureEnabled
    time.Duration.wp_Seconds math.wp_Ceil lease.wp_NewLessorAt srv_auth_tp_onHRd
    srv_uber_kit_on
    mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds
    mvcc.api.mvccApi_shapes_law
    mvcc.api.mvccApi_mvccReaders_split_law_holds mvcc.api.mvccApi_mvccRevTok_of_law_holds
    mvcc.api.mvccApi_mvccRevTok_persistent_law_holds mvcc.api.mvccApi_mvccClosed_rest_law_holds
    wp_newCorruptionChecker
    (fun _ => mvcc.api.watchableStore.HashStorage.wp_linked_answerH) schema.wp_NewAuthBackend v3compactor.wp_New
    EtcdServer.wp_restoreAlarmsObs EtcdServer.wp_NewUberApplier
    EtcdServer.wp_loadLeaseClaim backend.backend.wp_SetTxPostLockInsideApplyHook
    config.ServerConfig.wp_PeerDialTimeout membership.RaftCluster.wp_ID membership.RaftCluster.wp_Version
    (rafthttp.Transport.wp_StartRd hNTT) rafthttp.Transport.wp_AddRemote rafthttp.Transport.wp_AddPeer
    rafthttp.peer.wp_stop rafthttp.remote.wp_stop mvcc.api.mvccApi_watchableStore_Close_wp_api
    schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
    lease.lessor.wp_GetLease lease.lessor.wp_Attach lease.lessor.wp_Detach
    lease.lessor.wp_SetRangeDeleter lease.lessor.wp_Lookup lease.lessor.wp_GrantDomain
    lease.lessor.wp_Checkpoint lease.Lease.wp_TTL lease.lessor.wp_Promote lease.lessor.wp_Demote
    lease.lessor.wp_ExpiredLeasesC backend.backend.wp_ConcurrentReadTx backend.backend.wp_ReadTx
    backend.backend.wp_BatchTx backend.backend.wp_ForceCommit backend.backend.wp_Size
    backend.backend.wp_SizeInUse backend.concurrentReadTx.wp_RLock
    backend.concurrentReadTx.wp_RUnlock backend.concurrentReadTx.wp_UnsafeRange
    backend.readTx.wp_RLock backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
    backend.batchTxBuffered.wp_LockInsideApply backend.batchTxBuffered.wp_LockOutsideApply
    backend.batchTxBuffered.wp_UnsafeSeqPut backend.batchTxBuffered.wp_Unlock
    backend.batchTxBuffered.wp_UnsafeRange backend.batchTxBuffered.wp_UnsafeCreateBucket
    srvApi_wp_Propose EtcdServer.wp_MemberID EtcdServer.wp_Leader EtcdServer.wp_Term
    EtcdServer.wp_ForceSnapshot consistentIndex.wp_ConsistentIndex EtcdServer.wp_ClusterVersion
    srvApi_wp_MemSnapshot srvApi_wp_ApplyConfChange srvApi_wp_MemInitialState
    srvApi_wp_MemLastIndex srvApi_wp_MemFirstIndex srvApi_wp_MemTerm srvApi_wp_MemEntries
    srvApi_wp_Step srvApi_wp_ReportUnreachable srvApi_wp_ReportSnapshot EtcdServer.wp_Process
    EtcdServer.wp_IsIDRemoved EtcdServer.wp_ReportUnreachable EtcdServer.wp_ReportSnapshot
    backend.batchTxBuffered.wp_UnsafeDelete lease.lessor.wp_RevokeDomain v3alarm.AlarmStore.wp_Get
    bootstrappedServer.wp_Close
    backend.backend.wp_LockForSafeRangeDelete
    backend.backend.wp_UnlockForSafeRangeDelete
    backend.batchTxBuffered.wp_UnsafePut EtcdServer.wp_Compact
    raftNode_of_StartNode_law_holds srvTermPos_of_cluster_holds wp_clusterRestLaw membership.RaftCluster.wp_MembersMem
    bootstrappedServer.wp_CloseTag hLend

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel

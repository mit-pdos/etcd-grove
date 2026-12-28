/- zeldovich-4 (codex-1 #92 7692697015, item (b)). **The selected restart core linked** (`X04.coreSel`): the
selected-owner twin of `RestartNodeLinked`'s `X04.core`, `NewServer.wp_proofRCoreSel` with its callees' linked
results. It differs from `core` in three callees: the auth TP at its predicate form (`srv_auth_tp_onP`), the alarm
restore's observing spec (`EtcdServer.wp_restoreAlarmsObs`), and the hook constructor at any link
(`getTxPostLockInsideApplyHook.wp_proof_link`, as `NewServerFreshCoreLinked`'s). No hypothesis beyond the member's. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartNodeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerRestartCoreSel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornAlarmLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashesLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasSha256 etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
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

/-- (I-R, I-W, I-B, I-S, I-CU) **The selected restart core linked**, at every generation `L`: see the file header. -/
theorem coreSel (L : GooseLocalGS etcdDistGF) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    NewServer.specRCoreSel (GF := etcdDistGF) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  exact NewServer.wp_proofRCoreSel zap.Logger.wp_Error zap.wp_Error zap.Logger.wp_Info zap.Logger.wp_Warn
    v2stats.wp_NewServerStats membership.RaftCluster.wp_String v2stats.wp_NewLeaderStats types.ID.wp_String
    srvApi_wp_Ready srvApi_wp_Advance srvApi_wp_Stop srvApi_wp_Tick srvApi_wp_ReadIndex types.URLs.wp_StringSlice
    idutil.wp_NewGenerator notify.wp_NewNotifier wp_addFeatureGateMetrics prometheus.GaugeVec.wp_With
    membership.RaftCluster.wp_SetVersionChangedNotifier EtcdServer.wp_Logger config.ServerConfig.wp_ReqTimeout
    EtcdServer.wp_FeatureEnabled time.Duration.wp_Seconds math.wp_Ceil lease.wp_NewLessorAt srv_auth_tp_onP
    srv_uber_kit_on mvcc.api.mvccApi_New_wp_proof mvcc.api.mvccApi_persistent_law_holds
    mvcc.api.mvccApi_mvccState_reachable_law_holds mvcc.api.mvccApi_shapes_law
    mvcc.api.mvccApi_mvccImage_fresh_law_holds mvcc.api.mvccApi_etcdStorage_openM_law_holds
    mvcc.api.mvccApi_backendRestM_open_law_holds mvcc.api.mvccApi_mvccReaders_split_law_holds
    mvcc.api.mvccApi_mvccRevTok_of_law_holds mvcc.api.mvccApi_mvccRevTok_persistent_law_holds
    mvcc.api.mvccApi_mvccClosed_rest_law_holds mvcc.api.mvccApi_mvccStorageFor_rest_law_holds wp_newCorruptionChecker
    (fun _ => mvcc.api.watchableStore.HashStorage.wp_linked_answerH) schema.wp_NewAuthBackend v3compactor.wp_New
    EtcdServer.wp_restoreAlarmsObs EtcdServer.wp_NewUberApplier
    (EtcdServer.getTxPostLockInsideApplyHook.wp_proof_link consistentIndex.wp_ConsistentApplyingIndex
      consistentIndex.wp_UnsafeConsistentIndex consistentIndex.wp_SetConsistentIndex)
    EtcdServer.wp_loadLeaseClaim backend.backend.wp_SetTxPostLockInsideApplyHook config.ServerConfig.wp_PeerDialTimeout
    membership.RaftCluster.wp_ID membership.RaftCluster.wp_Version rafthttp.Transport.wp_Start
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

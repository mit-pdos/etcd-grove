/- Lean-first (no Rocq counterpart).

**`NewServer` at a lent first start, linked** (#92 F1, hSCF-glue 2026-12-11): `NewServer.wp_proofLent`
(`NewServerLent.lean`) at `wp_NewServerR`'s callees (the server built at auth on: `srv_auth_tp_on`, `srv_uber_kit_on`,
`Results.lean`) and the lent start's two own: the boot's storage at the backend's mode tag (`boot_storageM`, over mvcc's
linked open laws at the tag) and the bootstrapped record's close at the tag (`bootstrappedServer.wp_CloseTag`). The
component realization's lent first start (`specCaseComp_lentFresh`, `HSCFLent.lean`) takes its statement. A linking
module (`*Linked`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Results
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerLent
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootStoreM
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CloseMLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.StorageOpenMLinked

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section lentLinked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `boot_storageM.law` (`NewServerLentDefs.lean`): `boot_storageM` over mvcc's linked open laws at the tag. -/
theorem boot_storageM_law_holds : boot_storageM.law (GF := GF) (hG := hG) :=
  fun N bk Pk D E₁ γbe t hT hrb hbp hlp hcm hk hnc =>
    boot_storageM mvcc.api.mvccApi_mvccImage_fresh_law_holds mvcc.api.mvccApi_etcdStorage_openM_law_holds
      mvcc.api.mvccApi_backendRestM_open_law_holds hT N hrb bk Pk D E₁ γbe hbp hlp hcm hk hnc t

/-- **`NewServer.specLent`, linked** (#92 F1): `NewServer.wp_proofLent` at `wp_NewServerR`'s callees, with
`boot_storageM_law_holds` and `bootstrappedServer.wp_CloseTag`. -/
theorem wp_NewServerLent [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    NewServer.specLent (GF := GF) (hG := hG) :=
  NewServer.wp_proofLent zap.Logger.wp_Error zap.wp_Error zap.Logger.wp_Info zap.Logger.wp_Warn v2stats.wp_NewServerStats membership.RaftCluster.wp_String v2stats.wp_NewLeaderStats types.ID.wp_String_ptr bootstrappedRaft.wp_newRaftNode srvApi_wp_Ready srvApi_wp_Advance srvApi_wp_Stop srvApi_wp_Tick srvApi_wp_ReadIndex types.URLs.wp_StringSlice idutil.wp_NewGenerator notify.wp_NewNotifier wp_addFeatureGateMetrics prometheus.GaugeVec.wp_With membership.RaftCluster.wp_SetVersionChangedNotifier EtcdServer.wp_Logger config.ServerConfig.wp_ReqTimeout EtcdServer.wp_FeatureEnabled time.Duration.wp_Seconds_ptr math.wp_Ceil lease.wp_NewLessorAt srv_auth_tp_on srv_uber_kit_on mvcc.api.mvccApi_New_wp_proof mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds mvcc.api.mvccApi_shapes_law mvcc.api.mvccApi_mvccImage_fresh_law_holds mvcc.api.mvccApi_etcdStorage_open_law_holds mvcc.api.mvccApi_backendRest_open_law_holds mvcc.api.mvccApi_mvccReaders_split_law_holds mvcc.api.mvccApi_mvccRevTok_of_law_holds mvcc.api.mvccApi_mvccRevTok_persistent_law_holds mvcc.api.mvccApi_mvccClosed_rest_law_holds mvcc.api.mvccApi_mvccStorageFor_rest_law_holds wp_newCorruptionChecker mvcc.api.mvccApi_watchableStore_HashStorage_wp_api schema.wp_NewAuthBackend v3compactor.wp_New EtcdServer.wp_restoreAlarms EtcdServer.wp_NewUberApplier EtcdServer.wp_getTxPostLockInsideApplyHook backend.backend.wp_SetTxPostLockInsideApplyHook config.ServerConfig.wp_PeerDialTimeout membership.RaftCluster.wp_ID membership.RaftCluster.wp_Version rafthttp.Transport.wp_Start rafthttp.Transport.wp_AddRemote rafthttp.Transport.wp_AddPeer rafthttp.peer.wp_stop rafthttp.remote.wp_stop mvcc.api.mvccApi_watchableStore_Close_wp_api schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket lease.lessor.wp_GetLease lease.lessor.wp_Attach lease.lessor.wp_Detach lease.lessor.wp_SetRangeDeleter lease.lessor.wp_Lookup lease.lessor.wp_Grant lease.lessor.wp_Checkpoint lease.Lease.wp_TTL lease.lessor.wp_Promote lease.lessor.wp_Demote lease.lessor.wp_ExpiredLeasesC backend.backend.wp_ConcurrentReadTx backend.backend.wp_ReadTx backend.backend.wp_BatchTx backend.backend.wp_ForceCommit backend.backend.wp_Size backend.backend.wp_SizeInUse backend.concurrentReadTx.wp_RLock backend.concurrentReadTx.wp_RUnlock backend.concurrentReadTx.wp_UnsafeRange backend.readTx.wp_RLock backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange backend.batchTxBuffered.wp_LockInsideApply backend.batchTxBuffered.wp_LockOutsideApply backend.batchTxBuffered.wp_UnsafeSeqPut backend.batchTxBuffered.wp_Unlock backend.batchTxBuffered.wp_UnsafeRange backend.batchTxBuffered.wp_UnsafeCreateBucket srvApi_wp_Propose EtcdServer.wp_MemberID EtcdServer.wp_Leader EtcdServer.wp_Term EtcdServer.wp_ForceSnapshot consistentIndex.wp_ConsistentIndex EtcdServer.wp_ClusterVersion srvApi_wp_MemSnapshot srvApi_wp_ApplyConfChange srvApi_wp_MemInitialState srvApi_wp_MemLastIndex srvApi_wp_MemFirstIndex srvApi_wp_MemTerm srvApi_wp_MemEntries srvApi_wp_Step srvApi_wp_ReportUnreachable srvApi_wp_ReportSnapshot EtcdServer.wp_Process EtcdServer.wp_IsIDRemoved EtcdServer.wp_ReportUnreachable EtcdServer.wp_ReportSnapshot backend.batchTxBuffered.wp_UnsafeDelete lease.lessor.wp_Revoke v3alarm.AlarmStore.wp_Get bootstrappedServer.wp_Close
    backend.backend.wp_LockForSafeRangeDelete
    backend.backend.wp_UnlockForSafeRangeDelete
    backend.batchTxBuffered.wp_UnsafePut EtcdServer.wp_Compact
    raftNode_of_StartNode_law_holds srvTermPos_of_cluster_holds wp_clusterRestLaw
    boot_storageM_law_holds bootstrappedServer.wp_CloseTag

end lentLinked

end EtcdGrove
end Perennial

#print axioms Perennial.EtcdGrove.wp_NewServerLent

/- Lean-first (no Rocq counterpart).

**`NewServer`'s first start over the skeleton, linked** (G2 r2, d4 hSC M1, 2026-12-11): `NewServer.wp_proofFreshCore`
(`NewServerFreshCore.lean`) applied to its callees' linked results (the argument list of `wp_NewServerGAtA`,
`etcdserver/Results.lean`, the same callees in the same order) and to the tag-generic boot storage (`boot_storageM`)
and the error paths' close at the tag (`bootstrappedServer.wp_CloseTag`): `NewServer.specFreshK R L` from the seam's
and the lend's laws. A linking module by its name (`*Linked`). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.NewServerFreshCore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CISaved
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SaveRtCert
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshRtMeta
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Results
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CloseMLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootStoreM
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.StorageOpenMLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornAlarmLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashesLinked

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (G2 r2) **The core, linked**: `NewServer.specFreshK R L` at the seam's law (`bootFreshK.law`) and raft's lend
(`codeR_lend.law`). -/
theorem NewServer.wp_specFreshK [HasExt (sha256Ext sha256NoFilter)] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (L : GooseLocalGS GF) (R : Perennial.EtcdGrove.etcd_dist.Skel.ImgR GF)
    {qo : Option Qp} {Ho : ApplyNames → Perennial.EtcdGrove.etcd_dist.Skel.FreshBackendHo GF}
    (hBoot : Perennial.EtcdGrove.etcd_dist.Skel.bootFreshK.law R L true qo Ho)
    (SdL : GooseLocalGS GF → GName → w64 → IProp GF) (Rc : GooseLocalGS GF → GName → GName → IProp GF)
    (Rn : GooseLocalGS GF → GName → GName → WalNamesK GF → WalH GF → IProp GF)
    (hLend : Perennial.EtcdGrove.etcd_dist.Skel.codeR_lend.law R SdL Rc Rn L) :
    Perennial.EtcdGrove.etcd_dist.Skel.NewServer.specFreshK R SdL Rc Rn L qo Ho :=
  NewServer.wp_proofFreshCore
    (TMs := fun cl _ => @metaTMR _ _ _ _ _ cl) (HkS := hookSpec)
    (CIP := fun cl _ _ _ => srvCIP cl) (MSo := none) (SelG := fun k => k (default : GName))
    zap.Logger.wp_Error zap.wp_Error zap.Logger.wp_Info zap.Logger.wp_Warn
    v2stats.wp_NewServerStats membership.RaftCluster.wp_String v2stats.wp_NewLeaderStats
    types.ID.wp_String bootstrappedRaft.wp_newRaftNode srvApi_wp_Ready srvApi_wp_Advance
    srvApi_wp_Stop srvApi_wp_Tick srvApi_wp_ReadIndex types.URLs.wp_StringSlice
    idutil.wp_NewGenerator notify.wp_NewNotifier wp_addFeatureGateMetrics
    prometheus.GaugeVec.wp_With membership.RaftCluster.wp_SetVersionChangedNotifier
    EtcdServer.wp_Logger config.ServerConfig.wp_ReqTimeout EtcdServer.wp_FeatureEnabled
    time.Duration.wp_Seconds math.wp_Ceil lease.wp_NewLessorAt srv_auth_tp_onP
    ⟨apply_uber_apply_kv_latest, apply_uber_apply_admin_latest, apply_range_latest,
    apply_delete_range_latest, apply_put_latest, apply_txn_latest, apply_lease_revoke_latest,
    apply_UserAdd_fuelX,
    apply_RoleAdd_fuelX, apply_UserGrantRole_fuelX, apply_RoleGrantPermission_fuelX,
    apply_AuthEnable_fuelX, apply_AuthDisable_fuelX, apply_UserDelete_fuelX, apply_UserChangePassword_fuelX, apply_UserRevokeRole_fuelX, apply_RoleDelete_fuelX, apply_RoleRevokePermission_fuelX,
    apply_Authenticate_specX,
    EtcdGrove.apply.authApplierV3.Apply.wp_proofLatest
    Perennial.EtcdGrove.apply.wp_needAdminPermission,
    Perennial.EtcdGrove.apply.applierV3backend.wp_Apply⟩ mvcc.api.mvccApi_New_wp_proof
    mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds
    mvcc.api.mvccApi_shapes_law mvcc.api.mvccApi_mvccImage_fresh_law_holds
    mvcc.api.mvccApi_etcdStorage_open_law_holds mvcc.api.mvccApi_backendRest_open_law_holds
    mvcc.api.mvccApi_mvccReaders_split_law_holds mvcc.api.mvccApi_mvccRevTok_of_law_holds
    mvcc.api.mvccApi_mvccRevTok_persistent_law_holds mvcc.api.mvccApi_mvccClosed_rest_law_holds
    mvcc.api.mvccApi_mvccStorageFor_rest_law_holds wp_newCorruptionChecker
    (fun _ => mvcc.api.watchableStore.HashStorage.wp_linked_answerH) schema.wp_NewAuthBackend v3compactor.wp_New
    EtcdServer.wp_restoreAlarmsObs EtcdServer.wp_NewUberApplier
    (fun _ _ _ _ _ _ => inferInstance)
    (fun _ => EtcdServer.getTxPostLockInsideApplyHook.wp_proof_link consistentIndex.wp_ConsistentApplyingIndex
      consistentIndex.wp_UnsafeConsistentIndex consistentIndex.wp_SetConsistentIndex)
    EtcdServer.wp_loadLeaseClaim backend.backend.wp_SetTxPostLockInsideApplyHook
    config.ServerConfig.wp_PeerDialTimeout membership.RaftCluster.wp_ID membership.RaftCluster.wp_Version
    rafthttp.Transport.wp_Start rafthttp.Transport.wp_AddRemote rafthttp.Transport.wp_AddPeer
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
    (fun N bk Pk D E₁ γbe t Pr Hk hT hrb hbp hlp hcm hk hnc =>
      boot_storageM mvcc.api.mvccApi_mvccImage_fresh_law_holds mvcc.api.mvccApi_etcdStorage_openM_law_holds
        mvcc.api.mvccApi_backendRestM_open_law_holds hT N hrb bk Pk D E₁ γbe hbp hlp hcm hk hnc t Pr Hk)
    bootstrappedServer.wp_CloseTag L R hBoot SdL Rc Rn hLend
    Perennial.EtcdGrove.etcd_dist.Skel.selGLaw_default
    (fun {_ _ _ _ _ _ _} => sep_elim_right.trans srvBeHookedAny_of)

/-- I-L, I-B. **Saved-CI + `rtMeta` + `savedHookQ` + `bootSeal` fresh core, linked**: instantiates
`NewServer.wp_proofFreshCore` at `TMs := fun cl π γB P _ _ => rtMeta cl none π γB P (IrB γB) (QB γB)`
(preserving the caller's actual `IrB`/`QB`), `HkS := savedHookQ q`, `CIP := fun cl g γA _ _ => ciSaved g cl γA`,
`MSo := some (fun cl γA => iprop(∀ tag : Option Nat, srvMetaSnap cl γA (rtMeta cl tag)))`,
and `SelG := fun k => iprop(∃ g : GName, bootSeal g (W64 0) ∗ k g)`, discharging `h34` via `wp_postlock_savedQ_ci`,
`hSelG` via `selGLaw_exists`, and `hBeAny` via `srvBeHookedAny_ofTM (rtMeta_claimLaw _ none IrB QB)`. -/
theorem NewServer.wp_specFreshKSaved [HasExt (sha256Ext sha256NoFilter)] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (L : GooseLocalGS GF) (R : Perennial.EtcdGrove.etcd_dist.Skel.ImgR GF)
    (q : Qp)
    (IrB : backend.BNames → IProp GF := fun _ => iprop(True))
    (QB : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    {qo : Option Qp} {Ho : ApplyNames → Perennial.EtcdGrove.etcd_dist.Skel.FreshBackendHo GF}
    (hBoot : Perennial.EtcdGrove.etcd_dist.Skel.bootFreshK.law R L true qo Ho
      (TMs := fun cl _ π γB P _ _ => etcd_dist.Skel.rtMeta cl none π γB P (IrB γB) (QB γB))
      (CIP := fun cl g _ γA _ _ => ciSaved g cl γA)
      (MSo := some (fun cl γA => iprop(∀ tag : Option Nat, srvMetaSnap cl γA (etcd_dist.Skel.rtMeta cl tag))))
      (SelG := fun k => iprop(∃ g : GName, bootSeal g (W64 0) ∗ k g)))
    (SdL : GooseLocalGS GF → GName → w64 → IProp GF) (Rc : GooseLocalGS GF → GName → GName → IProp GF)
    (Rn : GooseLocalGS GF → GName → GName → WalNamesK GF → WalH GF → IProp GF)
    (hLend : Perennial.EtcdGrove.etcd_dist.Skel.codeR_lend.law R SdL Rc Rn L) :
    Perennial.EtcdGrove.etcd_dist.Skel.NewServer.specFreshK R SdL Rc Rn L qo Ho
      (TMs := fun cl _ π γB P _ _ => etcd_dist.Skel.rtMeta cl none π γB P (IrB γB) (QB γB))
      (HkS := savedHookQ q)
      (CIP := fun cl g _ γA _ _ => ciSaved g cl γA)
      (MSo := some (fun cl γA => iprop(∀ tag : Option Nat, srvMetaSnap cl γA (etcd_dist.Skel.rtMeta cl tag))))
      (SelG := fun k => iprop(∃ g : GName, bootSeal g (W64 0) ∗ k g)) :=
  NewServer.wp_proofFreshCore
    (TMs := fun cl _ π γB P _ _ => etcd_dist.Skel.rtMeta cl none π γB P (IrB γB) (QB γB))
    (HkS := savedHookQ q)
    (CIP := fun cl g _ γA _ _ => ciSaved g cl γA)
    (MSo := some (fun cl γA => iprop(∀ tag : Option Nat, srvMetaSnap cl γA (etcd_dist.Skel.rtMeta cl tag))))
    (SelG := fun k => iprop(∃ g : GName, bootSeal g (W64 0) ∗ k g))
    zap.Logger.wp_Error zap.wp_Error zap.Logger.wp_Info zap.Logger.wp_Warn
    v2stats.wp_NewServerStats membership.RaftCluster.wp_String v2stats.wp_NewLeaderStats
    types.ID.wp_String bootstrappedRaft.wp_newRaftNode srvApi_wp_Ready srvApi_wp_Advance
    srvApi_wp_Stop srvApi_wp_Tick srvApi_wp_ReadIndex types.URLs.wp_StringSlice
    idutil.wp_NewGenerator notify.wp_NewNotifier wp_addFeatureGateMetrics
    prometheus.GaugeVec.wp_With membership.RaftCluster.wp_SetVersionChangedNotifier
    EtcdServer.wp_Logger config.ServerConfig.wp_ReqTimeout EtcdServer.wp_FeatureEnabled
    time.Duration.wp_Seconds math.wp_Ceil lease.wp_NewLessorAt srv_auth_tp_onP
    ⟨apply_uber_apply_kv_latest, apply_uber_apply_admin_latest, apply_range_latest,
    apply_delete_range_latest, apply_put_latest, apply_txn_latest, apply_lease_revoke_latest,
    apply_UserAdd_fuelX,
    apply_RoleAdd_fuelX, apply_UserGrantRole_fuelX, apply_RoleGrantPermission_fuelX,
    apply_AuthEnable_fuelX, apply_AuthDisable_fuelX, apply_UserDelete_fuelX, apply_UserChangePassword_fuelX, apply_UserRevokeRole_fuelX, apply_RoleDelete_fuelX, apply_RoleRevokePermission_fuelX,
    apply_Authenticate_specX,
    EtcdGrove.apply.authApplierV3.Apply.wp_proofLatest
    Perennial.EtcdGrove.apply.wp_needAdminPermission,
    Perennial.EtcdGrove.apply.applierV3backend.wp_Apply⟩ mvcc.api.mvccApi_New_wp_proof
    mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds
    mvcc.api.mvccApi_shapes_law mvcc.api.mvccApi_mvccImage_fresh_law_holds
    mvcc.api.mvccApi_etcdStorage_open_law_holds mvcc.api.mvccApi_backendRest_open_law_holds
    mvcc.api.mvccApi_mvccReaders_split_law_holds mvcc.api.mvccApi_mvccRevTok_of_law_holds
    mvcc.api.mvccApi_mvccRevTok_persistent_law_holds mvcc.api.mvccApi_mvccClosed_rest_law_holds
    mvcc.api.mvccApi_mvccStorageFor_rest_law_holds wp_newCorruptionChecker
    (fun _ => mvcc.api.watchableStore.HashStorage.wp_linked_answerH) schema.wp_NewAuthBackend v3compactor.wp_New
    EtcdServer.wp_restoreAlarmsObs EtcdServer.wp_NewUberApplier
    (fun _ _ _ _ _ _ => inferInstance)
    (fun gBoot => wp_postlock_savedQ_ci gBoot q consistentIndex.wp_ConsistentApplyingIndex
      consistentIndex.wp_UnsafeConsistentIndex consistentIndex.wp_SetConsistentIndex)
    EtcdServer.wp_loadLeaseClaim backend.backend.wp_SetTxPostLockInsideApplyHook
    config.ServerConfig.wp_PeerDialTimeout membership.RaftCluster.wp_ID membership.RaftCluster.wp_Version
    rafthttp.Transport.wp_Start rafthttp.Transport.wp_AddRemote rafthttp.Transport.wp_AddPeer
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
    (fun N bk Pk D E₁ γbe t Pr Hk hT hrb hbp hlp hcm hk hnc =>
      boot_storageM mvcc.api.mvccApi_mvccImage_fresh_law_holds mvcc.api.mvccApi_etcdStorage_openM_law_holds
        mvcc.api.mvccApi_backendRestM_open_law_holds hT N hrb bk Pk D E₁ γbe hbp hlp hcm hk hnc t Pr Hk)
    bootstrappedServer.wp_CloseTag L R hBoot SdL Rc Rn hLend
    (Perennial.EtcdGrove.etcd_dist.Skel.selGLaw_exists (fun g => bootSeal g (W64 0)))
    (fun {_ _ _ _ _ _ _} => sep_elim_right.trans (srvBeHookedAny_ofTM (etcd_dist.Skel.rtMeta_claimLaw _ none IrB QB)))

/-- I-L, I-B. (`#92 7698274624`) **Saved-CI + `savedHookQ` + `bootSeal` fresh core with a publication-guarded
`lw`-indexed lock family**: instantiates `NewServer.wp_proofFreshCore` at any `TMs : Cluster → GName → TMFam GF`
satisfying `tmClaimLaw (TMs cl lw) (∃ nm : SrvLate, latePub lw nm)` (e.g. `tm86` + `claim86`), discharging `hBeAny`
via `srvBeHookedAny_ofTMR` with `#HpubP` at `NewServerFreshCore`'s `srvLpCtx` site. -/
theorem NewServer.wp_specFreshKSavedGuarded [HasExt (sha256Ext sha256NoFilter)] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (L : GooseLocalGS GF) (R : Perennial.EtcdGrove.etcd_dist.Skel.ImgR GF)
    (q : Qp)
    (TMs : Cluster → GName → TMFam GF)
    (hClaim : ∀ (cl : Cluster) (lw : GName),
      tmClaimLaw (GF := GF) (TMs cl lw) (iprop(∃ nm : SrvLate, latePub lw nm)))
    {qo : Option Qp} {Ho : ApplyNames → Perennial.EtcdGrove.etcd_dist.Skel.FreshBackendHo GF}
    (MSo : Option (Cluster → ApplyNames → IProp GF) :=
      some (fun cl γA => iprop(∀ tag : Option Nat, srvMetaSnap cl γA (etcd_dist.Skel.rtMeta cl tag))))
    (hBoot : Perennial.EtcdGrove.etcd_dist.Skel.bootFreshK.law R L true qo Ho
      (TMs := TMs)
      (CIP := fun cl g lw γA _ _ => etcd_dist.Skel.ciSavedFresh g lw cl γA)
      (MSo := MSo)
      (SelG := fun k => iprop(∃ g : GName, bootSeal g (W64 0) ∗ k g)))
    (SdL : GooseLocalGS GF → GName → w64 → IProp GF) (Rc : GooseLocalGS GF → GName → GName → IProp GF)
    (Rn : GooseLocalGS GF → GName → GName → WalNamesK GF → WalH GF → IProp GF)
    (hLend : Perennial.EtcdGrove.etcd_dist.Skel.codeR_lend.law R SdL Rc Rn L) :
    Perennial.EtcdGrove.etcd_dist.Skel.NewServer.specFreshK R SdL Rc Rn L qo Ho
      (TMs := TMs)
      (HkS := savedHookQ q)
      (CIP := fun cl g lw γA _ _ => etcd_dist.Skel.ciSavedFresh g lw cl γA)
      (MSo := MSo)
      (SelG := fun k => iprop(∃ g : GName, bootSeal g (W64 0) ∗ k g)) :=
  NewServer.wp_proofFreshCore
    (TMs := TMs)
    (HkS := savedHookQ q)
    (CIP := fun cl g lw γA _ _ => etcd_dist.Skel.ciSavedFresh g lw cl γA)
    (MSo := MSo)
    (SelG := fun k => iprop(∃ g : GName, bootSeal g (W64 0) ∗ k g))
    zap.Logger.wp_Error zap.wp_Error zap.Logger.wp_Info zap.Logger.wp_Warn
    v2stats.wp_NewServerStats membership.RaftCluster.wp_String v2stats.wp_NewLeaderStats
    types.ID.wp_String bootstrappedRaft.wp_newRaftNode srvApi_wp_Ready srvApi_wp_Advance
    srvApi_wp_Stop srvApi_wp_Tick srvApi_wp_ReadIndex types.URLs.wp_StringSlice
    idutil.wp_NewGenerator notify.wp_NewNotifier wp_addFeatureGateMetrics
    prometheus.GaugeVec.wp_With membership.RaftCluster.wp_SetVersionChangedNotifier
    EtcdServer.wp_Logger config.ServerConfig.wp_ReqTimeout EtcdServer.wp_FeatureEnabled
    time.Duration.wp_Seconds math.wp_Ceil lease.wp_NewLessorAt srv_auth_tp_onP
    ⟨apply_uber_apply_kv_latest, apply_uber_apply_admin_latest, apply_range_latest,
    apply_delete_range_latest, apply_put_latest, apply_txn_latest, apply_lease_revoke_latest,
    apply_UserAdd_fuelX,
    apply_RoleAdd_fuelX, apply_UserGrantRole_fuelX, apply_RoleGrantPermission_fuelX,
    apply_AuthEnable_fuelX, apply_AuthDisable_fuelX, apply_UserDelete_fuelX, apply_UserChangePassword_fuelX, apply_UserRevokeRole_fuelX, apply_RoleDelete_fuelX, apply_RoleRevokePermission_fuelX,
    apply_Authenticate_specX,
    EtcdGrove.apply.authApplierV3.Apply.wp_proofLatest
    Perennial.EtcdGrove.apply.wp_needAdminPermission,
    Perennial.EtcdGrove.apply.applierV3backend.wp_Apply⟩ mvcc.api.mvccApi_New_wp_proof
    mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds
    mvcc.api.mvccApi_shapes_law mvcc.api.mvccApi_mvccImage_fresh_law_holds
    mvcc.api.mvccApi_etcdStorage_open_law_holds mvcc.api.mvccApi_backendRest_open_law_holds
    mvcc.api.mvccApi_mvccReaders_split_law_holds mvcc.api.mvccApi_mvccRevTok_of_law_holds
    mvcc.api.mvccApi_mvccRevTok_persistent_law_holds mvcc.api.mvccApi_mvccClosed_rest_law_holds
    mvcc.api.mvccApi_mvccStorageFor_rest_law_holds wp_newCorruptionChecker
    (fun _ => mvcc.api.watchableStore.HashStorage.wp_linked_answerH) schema.wp_NewAuthBackend v3compactor.wp_New
    EtcdServer.wp_restoreAlarmsObs EtcdServer.wp_NewUberApplier
    (fun _ _ _ _ _ _ => inferInstance)
    (fun gBoot s γ ci cl TM Lk γw => etcd_dist.Skel.etcdserver.EtcdServer.getTxPostLockInsideApplyHook.wp_proofPostlockSavedQFresh gBoot γw q
      consistentIndex.wp_ConsistentApplyingIndex consistentIndex.wp_UnsafeConsistentIndex
      consistentIndex.wp_SetConsistentIndex s γ ci cl TM Lk)
    EtcdServer.wp_loadLeaseClaim backend.backend.wp_SetTxPostLockInsideApplyHook
    config.ServerConfig.wp_PeerDialTimeout membership.RaftCluster.wp_ID membership.RaftCluster.wp_Version
    rafthttp.Transport.wp_Start rafthttp.Transport.wp_AddRemote rafthttp.Transport.wp_AddPeer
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
    (fun N bk Pk D E₁ γbe t Pr Hk hT hrb hbp hlp hcm hk hnc =>
      boot_storageM mvcc.api.mvccApi_mvccImage_fresh_law_holds mvcc.api.mvccApi_etcdStorage_openM_law_holds
        mvcc.api.mvccApi_backendRestM_open_law_holds hT N hrb bk Pk D E₁ γbe hbp hlp hcm hk hnc t Pr Hk)
    bootstrappedServer.wp_CloseTag L R hBoot SdL Rc Rn hLend
    (Perennial.EtcdGrove.etcd_dist.Skel.selGLaw_exists (fun g => bootSeal g (W64 0)))
    (fun {_ _ _ cl lw _ _} => srvBeHookedAny_ofTMR (hClaim cl lw))

/-- I-L, I-B. (`#92 7699580112`) **Concrete fresh `freshRtMeta` + `ciSavedFresh` + `savedHookQ` + `bootSeal`
fresh core, linked**: specializes `NewServer.wp_specFreshKSavedGuarded` to
`TMs := fun cl lw π γB P _ _ => freshRtMeta cl none lw π γB P (IrB γB) (QB γB)` via `freshRtMeta_claimLaw_none`. -/
theorem NewServer.wp_specFreshKFreshRt [HasExt (sha256Ext sha256NoFilter)] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (L : GooseLocalGS GF) (R : Perennial.EtcdGrove.etcd_dist.Skel.ImgR GF)
    (q : Qp)
    (IrB : backend.BNames → IProp GF := fun _ => iprop(True))
    (QB : backend.BNames → w64 → IProp GF := fun _ _ => iprop(True))
    {qo : Option Qp} {Ho : ApplyNames → Perennial.EtcdGrove.etcd_dist.Skel.FreshBackendHo GF}
    (MSo : Option (Cluster → ApplyNames → IProp GF) :=
      some (fun cl γA => iprop(∀ tag : Option Nat, srvMetaSnap cl γA (etcd_dist.Skel.rtMeta cl tag))))
    (hBoot : Perennial.EtcdGrove.etcd_dist.Skel.bootFreshK.law R L true qo Ho
      (TMs := fun cl lw π γB P _ _ => etcd_dist.Skel.freshRtMeta cl none lw π γB P (IrB γB) (QB γB))
      (CIP := fun cl g lw γA _ _ => etcd_dist.Skel.ciSavedFresh g lw cl γA)
      (MSo := MSo)
      (SelG := fun k => iprop(∃ g : GName, bootSeal g (W64 0) ∗ k g)))
    (SdL : GooseLocalGS GF → GName → w64 → IProp GF) (Rc : GooseLocalGS GF → GName → GName → IProp GF)
    (Rn : GooseLocalGS GF → GName → GName → WalNamesK GF → WalH GF → IProp GF)
    (hLend : Perennial.EtcdGrove.etcd_dist.Skel.codeR_lend.law R SdL Rc Rn L) :
    Perennial.EtcdGrove.etcd_dist.Skel.NewServer.specFreshK R SdL Rc Rn L qo Ho
      (TMs := fun cl lw π γB P _ _ => etcd_dist.Skel.freshRtMeta cl none lw π γB P (IrB γB) (QB γB))
      (HkS := savedHookQ q)
      (CIP := fun cl g lw γA _ _ => etcd_dist.Skel.ciSavedFresh g lw cl γA)
      (MSo := MSo)
      (SelG := fun k => iprop(∃ g : GName, bootSeal g (W64 0) ∗ k g)) :=
  NewServer.wp_specFreshKSavedGuarded L R q
    (fun cl lw π γB P _ _ => etcd_dist.Skel.freshRtMeta cl none lw π γB P (IrB γB) (QB γB))
    (etcd_dist.Skel.freshRtMeta_claimLaw_none IrB QB) MSo hBoot SdL Rc Rn hLend

end linked

end EtcdGrove
end Perennial

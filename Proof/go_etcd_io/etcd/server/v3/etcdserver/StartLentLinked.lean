/- Lean-first (no Rocq counterpart).

**The crash-mode (lent) start's `Start`, linked** (d4-hSC lentstart, 2026-12-11, ported to `lean` by member-start
lead 5, 2026-12-12, for the image arm of `start`, ledger 2026-12-12 (b)): `EtcdServer.wp_StartL L`, `Start.spec (some L) srvStopLeft`,
from `Start.wp_proof` and `start.wp_proof` at the mode over `run.wp_proofG (some L) srvStopLeft`, its stop's cleanup
`stop_cleanup_crash` (`StopCrash.lean`, `stopCleanupImage.specCrash`) and every other callee the generated `Link.lean`'s
`wp_Start` uses. The apply loop's batch at the mode is `applyAll.wp_proofBatch (some L)` (`wp_applyAllBatchL`), over the
mode's two facts: the ticket monotone (`SrvLent.TkMono`) and the store's floor raise at the snapshot's durable commit
(`SrvLent.rmOpt (some L)`, `SnapOwnLSnap.lean`: the P15 2+3 batch's law, a hypothesis until it lands); its snapshot
arm at the mode, `applyAll.specSnapM (some L)`, is `applyAll.wp_proofSnapCrash` over `applySnapshot.wp_proof_snapCrash`
(`wp_applyAllSnapL`), over the member guarantee's content `SrvLent.memOkS` (`SrvStore.lean`: the member's store over its
interface, with its commit obligation). `wp_StartL` takes the three facts as `SrvLent.startOk L`.

Hand-written (gen-link links `wp_Start` only at `none`); a linking module by its name (`*Linked`, `etc/tier-check.py`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLentOk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyAllSnapCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__applySnapshotCrash
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.StorageOpenMLinked

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org go_etcd_io.raft.v3

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`applyAll`'s batch at a lent first start**, linked: `applyAll.wp_proofBatch (some L)` at `Link.lean`'s callees
(`wp_applyAll`'s), over the mode's ticket monotonicity and floor raise. -/
theorem EtcdServer.wp_applyAllBatchL [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (L : SrvLent GF) (hmono : L.TkMono) (hrm : SrvLent.rmOpt (GF := GF) (some L)) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) :=
  EtcdServer.applyAll.wp_proofBatch (some L) hmono hrm EtcdServer.wp_applySnapshot EtcdServer.wp_applyEntries EtcdServer.wp_Backend EtcdServer.wp_Logger backend.wp_VerifyBackendConsistency EtcdServer.wp_snapshotIfNeededAndCompactRaftLog raftpb.Message.wp_GetTerm EtcdServer.wp_createMergedSnapshotMessage EtcdServer.wp_sendMergedSnap raftpb.Message.wp_GetTo EtcdServer.wp_ReportSnapshot mvcc.api.mvccApi_shapes_law mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds mvcc.api.mvccApi_mvccImage_snapshot_law_holds mvcc.api.mvccApi_mvccBackend_join_law_holds mvcc.api.mvccApi_mvccBackend_excl_law_holds backend.backend.wp_Snapshot storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket wp_IsEmptySnap consistentIndex.wp_SetRaftTerm

/-- **`applySnapshot`'s crash arm**, linked: `applySnapshot.wp_proof_snapCrash` at `Link.lean`'s callees
(`wp_applySnapshot`'s, mvcc's open and restore at the mode). -/
theorem EtcdServer.wp_applySnapshotSnapLink [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (links : ReadNames → Nat → GName → TLink GF) (hLink : ∀ γr k0 lw, SnapLink γr lw (links γr k0 lw)) :
    ∀ L : SrvLent GF, EtcdServer.applySnapshot.specSnapM (GF := GF) (hG := hG) (some L) links :=
  EtcdServer.applySnapshot.wp_proof_snapCrash links hLink wp_IsEmptySnap EtcdServer.wp_Logger zap.Logger.wp_Info EtcdServer.wp_loadLeaseClaim EtcdServer.wp_leaseDemote backend.backend.wp_ReadTx backend.readTx.wp_RLock backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange zap.wp_Uint64 raftpb.SnapshotMetadata.wp_GetIndex raftpb.SnapshotMetadata.wp_GetTerm storage.wp_OpenSnapshotBackend storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket consistentIndex.wp_SetBackend (fun D => lease.lessor.Recover.wp_proofDomain D lease.lessor.wp_initAndRecover) (EtcdServer.getTxPostLockInsideApplyHook.wp_proof_link consistentIndex.wp_ConsistentApplyingIndex consistentIndex.wp_UnsafeConsistentIndex consistentIndex.wp_SetConsistentIndex) backend.backend.wp_SetTxPostLockInsideApplyHook consistentIndex.wp_ConsistentIndex schema.wp_NewAlarmBackend v3alarm.AlarmStore.wp_Recover schema.wp_NewAuthBackend schema.wp_NewMembershipBackend membership.RaftCluster.wp_SetBackend backend.backend.wp_Close membership.RaftCluster.wp_Recover rafthttp.Transport.wp_RemoveAllPeers rafthttp.Transport.wp_AddPeer EtcdServer.wp_MemberID membership.RaftCluster.wp_MembersMem EtcdServer.wp_NewUberApplier lease.lessor.wp_GetLease lease.lessor.wp_Attach lease.lessor.wp_Detach lease.lessor.wp_SetRangeDeleter lease.lessor.wp_Lookup lease.lessor.wp_GrantDomain lease.lessor.wp_Checkpoint lease.Lease.wp_TTL lease.lessor.wp_RevokeDomain EtcdServer.wp_Leader EtcdServer.wp_Term EtcdServer.wp_ForceSnapshot v3alarm.AlarmStore.wp_Get auth.authStore.wp_Recover traceutil.wp_TODO mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_shapes_law mvcc.api.mvccApi_mvccW_alloc_law_holds mvcc.api.mvccApi_etcdStorage_openM_law_holds mvcc.api.mvccApi_backendRestM_open_law_holds mvcc.api.mvccApi_mvccBackend_join_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds

/-- I-L. Plain server instance of the crash snapshot walk. -/
theorem EtcdServer.wp_applySnapshotSnapL [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    ∀ L : SrvLent GF, EtcdServer.applySnapshot.specSnapM (GF := GF) (hG := hG) (some L) :=
  EtcdServer.wp_applySnapshotSnapLink (fun γr _ lw => srvLink γr.raft.raft lw)
    (fun γr _ lw => snapLink_srvLink γr lw)

/-- **`applyAll`'s snapshot arm at a lent first start**, linked: `applyAll.wp_proofSnapCrash` over the mode's tie, at
`Link.lean`'s callees (`wp_applyAll`'s) and `wp_applySnapshotSnapLink`. -/
theorem EtcdServer.wp_applyAllSnapLink [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (links : ReadNames → Nat → GName → TLink GF) (hLink : ∀ γr k0 lw, SnapLink γr lw (links γr k0 lw))
    (L : SrvLent GF) (hLA : L.memOkS) :
    EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L) links :=
  EtcdServer.applyAll.wp_proofSnapCrash links L hLA (EtcdServer.wp_applySnapshotSnapLink links hLink L) EtcdServer.wp_applyEntries.2 EtcdServer.wp_Backend EtcdServer.wp_Logger backend.wp_VerifyBackendConsistency EtcdServer.wp_snapshotIfNeededAndCompactRaftLog.2 raftpb.Message.wp_GetTerm (EtcdServer.createMergedSnapshotMessage.caughtUp_of_spec EtcdServer.wp_createMergedSnapshotMessage) EtcdServer.wp_sendMergedSnap raftpb.Message.wp_GetTo EtcdServer.wp_ReportSnapshot mvcc.api.mvccApi_shapes_law mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds mvcc.api.mvccApi_mvccImage_snapshot_law_holds mvcc.api.mvccApi_mvccBackend_join_law_holds mvcc.api.mvccApi_mvccBackend_excl_law_holds backend.backend.wp_Snapshot storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket wp_IsEmptySnap consistentIndex.wp_SetRaftTerm

/-- I-L. Plain specialization of the crash snapshot job. -/
theorem EtcdServer.wp_applyAllSnapL [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (L : SrvLent GF) (hLA : L.memOkS) :
    EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L) :=
  EtcdServer.wp_applyAllSnapLink (fun γr _ lw => srvLink γr.raft.raft lw)
    (fun γr _ lw => snapLink_srvLink γr lw) L hLA

/-- I-L. Link the run loop at the installed protocol. The three callees
that touch the apply invariant all use the very same selector. -/
theorem EtcdServer.wp_runL_of_jobs [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (links : ReadNames → Nat → GName → TLink GF) (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF) (L : SrvLent GF)
    (qo : Option Qp := none)
    (hAB : EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) links prs qo)
    (hAS : EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L) links prs qo) :
    EtcdServer.run.spec (GF := GF) (hG := hG) (some L) srvStopLeft links prs qo :=
  EtcdServer.run.wp_proofLink (hRdS := mvcc.api.mvccApi_mvccReaders_split_law_holds) links prs qo (some L) srvStopLeft schedule.Scheduler.wp_Stop raftNode.wp_stop
    (hCl := (stop_cleanup_crash EtcdServer.wp_Cleanup storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave
      backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID
      schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket mvcc.api.mvccApi_mvccReaders_split_law_holds
      mvcc.api.mvccApi_mvccClosed_rest_law_holds mvcc.api.mvccApi_mvccBackend_join_law_holds
      srvTermPos_of_cluster_holds auth.authStore.wp_Close links prs qo :
        stopCleanupImage.specCrash (GF := GF) (hG := hG) links prs qo) L)
    EtcdServer.wp_Logger raftpb.SnapshotMetadata.wp_GetIndex raftpb.SnapshotMetadata.wp_GetTerm
    schedule.wp_NewFIFOScheduler EtcdServer.wp_getLead EtcdServer.wp_setLead EtcdServer.wp_isLeader
    notify.Notifier.wp_Notify v2stats.ServerStats.wp_BecomeLeader EtcdServer.wp_leaseDemote EtcdServer.wp_kickLeasePrimary EtcdServer.wp_getCommittedIndex
    EtcdServer.wp_setCommittedIndex raftNode.wp_start raftNode.wp_apply schedule.wp_NewJob
    schedule.Scheduler.wp_Schedule

/-- I-L. (ledger "Amendment D1 run channel and row") **The run loop at a lent mode, at any families**: `wp_runL_of_jobs`
with `run.wp_proofLink`'s families (the server's CI predicate, the hook's triple and predicate, the batch-lock family
per generation, the starting generation, the mirror row, the reload's certificate and the row's seed, the applier's
channel and backend row) and its laws as hypotheses, the stop's cleanup `stop_cleanup_crash` at them (its freeze law
`hFz`, the row's quarter `rowOwn` and its view at the stop `hRowV`: ledger "Amendment D1 run row at stop"). The selected restart's instance (codex-1's `wp_applyEntryNormalCrRestart`) states its
`hAB`/`hAS` at its families and passes them here. -/
theorem EtcdServer.wp_runL_of_jobsF [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (links : ReadNames → Nat → GName → TLink GF) (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF) (L : SrvLent GF)
    (qo : Option Qp)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF)
    (HkSp : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    (TMt : Cluster → Option Nat → TMFam GF) (tag0 : Option Nat)
    (MirK : RNNames GF → w64 → Nat → IProp GF) (RtC : Cluster → w64 → w64 → IProp GF)
    (MirS : ApplyNames → RNNames GF → IProp GF)
    (Chan : ApplyNames → GName → apply.KChan GF) (be : Loc → apply.AEnv GF → GName → IProp GF)
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family, by tag
    (TMht : Cluster → Option Nat → ApplyNames → TMFam GF)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkSp γ ci cl TM lw f)] [hMP : ∀ γn rt n, Persistent (MirK γn rt n)]
    (hAB : ∀ tag : Option Nat, EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) links prs qo CIPc Tripc HkSp
      (TMsc := fun cl => TMt cl tag) (be := be) (Chan := Chan) (TMsch := fun cl => TMht cl tag))
    (hAS : ∀ tag : Option Nat,
      EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L.forInstall) links prs qo CIPc HkSp TMt tag RtC be Chan TMht)
    (hKit : runKitLaw MirK Tripc CIPc) (hNext : runNextLaw MirK) (hRtC : runRtCLaw MirK RtC)
    (hSeed : runSeedLaw MirK MirS) (hLS : runLoadLaw CIPc MirK) (hRevL : runRevokeLaw (hG := hG) HkSp TMt)
    (hFz : ∀ cl tag, tmFreezeLawH (GF := GF) (hG := hG) cl (TMt cl tag) (CIPc cl) (TMht cl tag))
    (rowOwn : mvcc.api.MvccName → mvcc.KBReal → IProp GF)
    (hRowV : ∀ s E lw, be s E lw ⊢ srvBeOwnLent (GF := GF) s E lw ∗ ∃ d : mvcc.KBReal,
      ⌜E.BkTie = srvBkTie d⌝ ∗ inv shareN (srvShare E.γ d E.γl) ∗ rowOwn E.γ d) :
    EtcdServer.run.spec (GF := GF) (hG := hG) (some L) srvStopLeft links prs qo CIPc HkSp TMt tag0 MirS Chan be TMht :=
  EtcdServer.run.wp_proofLink (hRdS := mvcc.api.mvccApi_mvccReaders_split_law_holds) links prs qo (some L) srvStopLeft schedule.Scheduler.wp_Stop raftNode.wp_stop
    EtcdServer.wp_Logger raftpb.SnapshotMetadata.wp_GetIndex raftpb.SnapshotMetadata.wp_GetTerm
    schedule.wp_NewFIFOScheduler EtcdServer.wp_getLead EtcdServer.wp_setLead EtcdServer.wp_isLeader
    notify.Notifier.wp_Notify v2stats.ServerStats.wp_BecomeLeader EtcdServer.wp_leaseDemote EtcdServer.wp_kickLeasePrimary EtcdServer.wp_getCommittedIndex
    EtcdServer.wp_setCommittedIndex raftNode.wp_start raftNode.wp_apply schedule.wp_NewJob
    schedule.Scheduler.wp_Schedule CIPc Tripc HkSp TMt tag0 MirK RtC MirS Chan be TMht hAB hAS
    (hCl := (stop_cleanup_crash EtcdServer.wp_Cleanup storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave
      backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID
      schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket mvcc.api.mvccApi_mvccReaders_split_law_holds
      mvcc.api.mvccApi_mvccClosed_rest_law_holds mvcc.api.mvccApi_mvccBackend_join_law_holds
      srvTermPos_of_cluster_holds auth.authStore.wp_Close links prs qo CIPc HkSp TMt TMht hFz Chan be rowOwn hRowV :
        stopCleanupImage.specCrash (GF := GF) (hG := hG) links prs qo CIPc HkSp TMt Chan be TMht) L)
    hKit hNext hRtC hSeed hLS hRevL

/-- I-L. The ordinary batch is the only missing job once the selected
link implements snapshot swap, restore and the new backend's hooks. -/
theorem EtcdServer.wp_runL_of_batch [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (links : ReadNames → Nat → GName → TLink GF) (hLink : ∀ γr k0 lw, SnapLink γr lw (links γr k0 lw))
    (L : SrvLent GF) (hLA : L.memOkS)
    (hAB : EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) links) :
    EtcdServer.run.spec (GF := GF) (hG := hG) (some L) srvStopLeft links :=
  EtcdServer.wp_runL_of_jobs links (fun _ _ _ _ => iprop(True)) L none hAB (EtcdServer.wp_applyAllSnapLink links hLink L hLA)

/-- I-L. Plain-link instance of the linked run proof. -/
theorem EtcdServer.wp_runL [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (L : SrvLent GF)
    (hAB : EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L))
    (hAS : EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L)) :
    EtcdServer.run.spec (GF := GF) (hG := hG) (some L) srvStopLeft :=
  EtcdServer.wp_runL_of_jobs (fun γr _ lw => srvLink γr.raft.raft lw) (fun _ _ _ _ => iprop(True)) L none
    hAB hAS

/-- I-L. The apply loop and its caller use the same link for every server and boot prefix. -/
theorem EtcdServer.wp_startL_of_run [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (links : ReadNames → Nat → GName → TLink GF) (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF) (L : SrvLent GF)
    (qo : Option Qp := none)
    (hRun : EtcdServer.run.spec (GF := GF) (hG := hG) (some L) srvStopLeft links prs qo) :
    EtcdServer.start.spec (GF := GF) (hG := hG) (some L) srvStopLeft links prs qo :=
  EtcdServer.start.wp_proofLinkF (lent := some L) (IL := srvStopLeft) links prs qo
    EtcdServer.wp_Logger zap.Logger.wp_Info zap.wp_String zap.wp_Uint64 wait.wp_New wait.wp_NewTimeList
    wait.timeList.wp_Wait wait.timeList.wp_Trigger read.wp_NewRead notify.wp_NewNotifier EtcdServer.wp_MemberID
    EtcdServer.wp_Cluster membership.RaftCluster.wp_ID types.ID.wp_String semver.Version.wp_String version.wp_Cluster
    prometheus.GaugeVec.wp_With hRun EtcdServer.wp_ApplyWait EtcdServer.wp_Done EtcdServer.wp_Stopping
    EtcdServer.wp_LeaderChanged EtcdServer.wp_FirstCommitInTermNotify EtcdServer.wp_NextRequestID
    EtcdServer.wp_RequestTimeout EtcdServer.wp_AppliedIndex raftNode.wp_ReadState raftNode.wp_ReadIndex EtcdServer.wp_raftRequest srvApi_wp_Status
    mvcc.api.mvccApi_mvccReaders_split_law_holds startMSLaw_default

/-- I-L. (ledger "Amendment D1 start at the families") **`start` at a lent mode, at any families**: `wp_startL_of_run`
with `run` at the families (`wp_runL_of_jobsF`'s) and the built row's meta-snapshot bundle `MSt` with its law `hMS`
(`run`'s meta-snapshot rows at every generation and the mirror row's seed off it). -/
theorem EtcdServer.wp_startL_of_runF [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (links : ReadNames → Nat → GName → TLink GF) (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF) (L : SrvLent GF)
    (qo : Option Qp)
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF}
    {HkSp : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    {TMt : Cluster → Option Nat → TMFam GF} {tag0 : Option Nat}
    {MirS : ApplyNames → RNNames GF → IProp GF}
    {Chan : ApplyNames → GName → apply.KChan GF} {be : Loc → apply.AEnv GF → GName → IProp GF}
    {TMht : Cluster → Option Nat → ApplyNames → TMFam GF}
    (MSt : Cluster → ApplyNames → RNNames GF → IProp GF) [hMSP : ∀ cl γ γn, Persistent (MSt cl γ γn)]
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkSp γ ci cl TM lw f)]
    (hRun : EtcdServer.run.spec (GF := GF) (hG := hG) (some L) srvStopLeft links prs qo CIPc HkSp TMt tag0 MirS Chan be
      TMht)
    (hMS : ∀ cl γ γn, MSt cl γ γn ⊢ (∀ tag : Option Nat, srvMetaSnap (GF := GF) cl γ (TMt cl tag)) ∗ MirS γ γn) :
    EtcdServer.start.spec (GF := GF) (hG := hG) (some L) srvStopLeft links prs qo CIPc HkSp TMt tag0 MSt Chan be TMht :=
  EtcdServer.start.wp_proofLinkF (lent := some L) (IL := srvStopLeft) links prs qo
    EtcdServer.wp_Logger zap.Logger.wp_Info zap.wp_String zap.wp_Uint64 wait.wp_New wait.wp_NewTimeList
    wait.timeList.wp_Wait wait.timeList.wp_Trigger read.wp_NewRead notify.wp_NewNotifier EtcdServer.wp_MemberID
    EtcdServer.wp_Cluster membership.RaftCluster.wp_ID types.ID.wp_String semver.Version.wp_String version.wp_Cluster
    prometheus.GaugeVec.wp_With hRun EtcdServer.wp_ApplyWait EtcdServer.wp_Done EtcdServer.wp_Stopping
    EtcdServer.wp_LeaderChanged EtcdServer.wp_FirstCommitInTermNotify EtcdServer.wp_NextRequestID
    EtcdServer.wp_RequestTimeout EtcdServer.wp_AppliedIndex raftNode.wp_ReadState raftNode.wp_ReadIndex EtcdServer.wp_raftRequest srvApi_wp_Status
    mvcc.api.mvccApi_mvccReaders_split_law_holds hMS

/-- I-L. Link both startup calls to the running server at the selected link. -/
theorem EtcdServer.wp_StartL_of_run [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (links : ReadNames → Nat → GName → TLink GF) (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF) (L : SrvLent GF)
    (qo : Option Qp := none)
    (hRun : EtcdServer.run.spec (GF := GF) (hG := hG) (some L) srvStopLeft links prs qo)
    -- (#99 boot6) with the pool, `CompactHashCheck`'s spec (not linked yet); without, nothing
    (pool : Bool := false)
    (hCHC : pool = true → corruptionChecker.CompactHashCheck.spec (GF := GF) (hG := hG) := by intro h; cases h) :
    EtcdServer.Start.spec (GF := GF) (hG := hG) (some L) srvStopLeft links prs qo pool :=
  EtcdServer.Start.wp_proofLink (lent := some L) (IL := srvStopLeft) (pool := pool) links prs qo
    (EtcdServer.wp_startL_of_run links prs L qo hRun) EtcdServer.wp_GoAttach EtcdServer.wp_Logger
    EtcdServer.wp_adjustTicks EtcdServer.wp_publishV3 config.ServerConfig.wp_ReqTimeout EtcdServer.wp_purgeFile
    wp_monitorFileDescriptor EtcdServer.wp_monitorClusterVersions EtcdServer.wp_monitorStorageVersion
    read.Read.wp_LinearizableReadLoop EtcdServer.wp_monitorKVHash EtcdServer.wp_monitorCompactHash
    EtcdServer.wp_monitorDowngrade EtcdServer.wp_leasePrimaryLoop corruptionChecker.wp_PeriodicCheck hCHC
    mvcc.api.mvccApi_persistent_law_holds

/-- **`start` at a lent first start**, linked (`Link.lean`'s `wp_start` with `wp_runL` for `wp_run`). -/
theorem EtcdServer.wp_startL [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (L : SrvLent GF)
    (hAB : EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L))
    (hAS : EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L)) :
    EtcdServer.start.spec (GF := GF) (hG := hG) (some L) srvStopLeft :=
  EtcdServer.wp_startL_of_run (fun γr _ lw => srvLink γr.raft.raft lw) (fun _ _ _ _ => iprop(True)) L none (EtcdServer.wp_runL L hAB hAS)

/-- **`Start` at a lent first start**, linked (`Link.lean`'s `wp_Start` with `wp_startL` for `wp_start`): for every lent
mode `L`, at the mode's facts `SrvLent.startOk` (its ticket's monotonicity, its floor raise and the member guarantee's content). -/
theorem EtcdServer.wp_StartL [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    -- (#99 boot6) with the pool, `CompactHashCheck`'s spec (not linked yet)
    (pool : Bool := false)
    (hCHC : pool = true → corruptionChecker.CompactHashCheck.spec (GF := GF) (hG := hG) := by intro h; cases h) :
    ∀ L : SrvLent GF, L.startOk →
      EtcdServer.Start.spec (GF := GF) (hG := hG) (some L) srvStopLeft (pool := pool) := fun L ⟨hmono, hrm, hLA⟩ =>
  EtcdServer.wp_StartL_of_run (fun γr _ lw => srvLink γr.raft.raft lw) (fun _ _ _ _ => iprop(True)) L none
    (EtcdServer.wp_runL_of_batch (fun γr _ lw => srvLink γr.raft.raft lw)
      (fun γr _ lw => snapLink_srvLink γr lw) L hLA (EtcdServer.wp_applyAllBatchL L hmono hrm)) pool hCHC

/-- **`Start` with the gRPC run pool** (#99 boot6, 2026-12-19): the server Link's `wp_Start` at `pool := true`, over
`CompactHashCheck`'s spec (not linked yet; the dist member's checks may run). -/
theorem EtcdServer.wp_StartPool [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (hCHC : corruptionChecker.CompactHashCheck.spec (GF := GF) (hG := hG)) :
    EtcdServer.Start.spec (GF := GF) (hG := hG) (pool := true) :=
  EtcdServer.Start.wp_proof (pool := true) EtcdServer.wp_start EtcdServer.wp_GoAttach EtcdServer.wp_Logger
    EtcdServer.wp_adjustTicks EtcdServer.wp_publishV3 config.ServerConfig.wp_ReqTimeout EtcdServer.wp_purgeFile
    wp_monitorFileDescriptor EtcdServer.wp_monitorClusterVersions EtcdServer.wp_monitorStorageVersion
    read.Read.wp_LinearizableReadLoop EtcdServer.wp_monitorKVHash EtcdServer.wp_monitorCompactHash
    EtcdServer.wp_monitorDowngrade EtcdServer.wp_leasePrimaryLoop corruptionChecker.wp_PeriodicCheck (fun _ => hCHC)
    mvcc.api.mvccApi_persistent_law_holds

end linked

end EtcdGrove
end Perennial

/- Lean-first (no Rocq counterpart).
I-B, I-F, I-L. **Linked selected-owner fresh `bootstrapBackend(cfg, false)`** (`wp_bootstrapBackendFirstSel`):
links `bootstrapBackend.wp_proofFirstExistSel` against `Link.lean`, `storage.wp_OpenBackendIn`,
`consistentIndex.SetBackend.wp_proofNC`, and `bootstrapBackend.metaSnap_rdTrue` at
`E_swap = ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN` and `rd = true`, and plugs it into `dataU.bootstrapBackend_holdsB_Sel`.
Linking tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootstrapBackendFirstSel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornBackendSel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFinalizeSel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartBackendPrLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetBackendNC

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

section linkedFirstSel
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [HasExt reflectExt] [HasExt idIssueExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Linked `bootstrapBackend.specFirstExistSel` at `E_swap = ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN` and `rd = true`,
using `storage.wp_OpenBackendIn`, `consistentIndex.SetBackend.wp_proofNC`, and `bootstrapBackend.metaSnap_rdTrue`. -/
theorem wp_bootstrapBackendFirstSel [HasExt reflectExt] :
    bootstrapBackend.specFirstExistSel (GF := GF) (hG := hG)
      (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN) true := by
  intro _ _
  have hE : (↑applyN : CoPset) ⊆ ((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN :=
    etcd_dist.Skel.setBackend_masks.2.2
  have hMS : bootstrapBackend.metaSnap.lawAt (GF := GF) true :=
    bootstrapBackend.metaSnap_rdTrue backend.backend.wp_ReadTx backend.readTx.wp_RLock
      backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
      (backend.readTx.UnsafeRange.wp_proofBL backend.baseReadTx.wp_UnsafeRange) schema.bucket.wp_ID
      schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
  exact bootstrapBackend.wp_proofFirstExistSel (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN) hE true
    config.ServerConfig.wp_BackendPath wp_NewConsistentIndex storage.wp_NewBackendHooks
    storage.wp_OpenBackendIn consistentIndex.SetBackend.wp_proofNC backend.backend.wp_BatchTx
    schema.wp_CreateMetaBucket consistentIndex.wp_ConsistentIndex zap.Logger.wp_Info zap.wp_Uint64
    storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave
    backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID
    schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket mvcc.api.mvccApi_mvccW_alloc_law_holds
    hMS backend.backend.wp_Size backend.backend.wp_SizeInUse go_humanize.wp_Bytes zap.wp_Int64
    zap.wp_String schema.wp_Validate zap.Logger.wp_Error zap.wp_Error backend.backend.wp_Close
    wp_syncBackendDir

end linkedFirstSel

section linkedDataBornSel
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [HasExt reflectExt] [HasExt idIssueExt] [go.BasicIntoValInj]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-F, I-L. Linked `dataU.bootstrapBackend_holdsB_Sel` discharging `wp_bootstrapBackendFirstSel`
and all 7 standard hook callee specs (`OnPreCommitUnsafe`, `UnsafeSave`, `UnsafePut`, `UnsafeRange`,
`ID`, `Name`, `IsSafeRangeBucket`), leaving only `openCertBSel` (live-commit `liveStageR`) and `hEx`. -/
theorem wp_dataU_bootstrapBackend_holdsB_Sel [HasExt reflectExt]
    (c : etcd_dist.Skel.DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : etcd_dist.Skel.BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hdd : c.dd = cfg.DataDir') (hcl : p.cl = c.cl)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C)
    (hwb : p.N + 7 + bootWB ≤ backend.wbInit) (hdbo : storage.dbOpensOk)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; ThreadBoundLe GF (2 ^ 29))
    (hR : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; ReceiptBoundLe GF (2 ^ 60))
    (hEx : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
      EtcdGrove.bootstrapBackend.existHalfIff.law (GF := GF))
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
      etcd_dist.Skel.walLbF (P := etcd_dist.Skel.skelP) etcd_dist.Skel.walOf γf)
    [∀ γf j, Timeless (WLb γf j)] :
    letI : GooseLocalGS GF := Robust.atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ∀ (γd : GName) (ss : Loc) (Q : etcd_dist.Skel.DA → Unit → IProp GF) (Lk : TLink GF)
      (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗ ⌜bootCfgOk cfg⌝ ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos p.cl ∗ £ 3 ∗
        etcd_dist.Skel.isDataStoreUB c img eqD L γd WLb ∗ etcd_dist.Skel.snapUB c L γd ss ∗
        etcd_dist.Skel.openCertBSel c L γd ∗
        etcd_dist.Skel.openLinkB c L Lk γr k0 ∗ Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗
        Fs.osAUncX (L := Robust.atCtxD L) (fun d => iprop(etcd_dist.Skel.dataAbsU (GF := GF) γd (1 : Qp).half d ∗
          ⌜∀ D0, (d.db = some D0 ∨ d.pend = some D0) → etcd_dist.Skel.bkPreImageU D0⌝))
          (fun d _ => etcd_dist.Skel.dataAbsU (GF := GF) γd (1 : Qp).half (etcd_dist.Skel.openStep d)) Q
          etcd_dist.Skel.dataMB }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend)) (Val #cfg)) (Val #false))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        (⌜err = GoInterface.nil⌝ ∗ (∃ d, Q d ()) ∗ etcd_dist.Skel.isDataStoreOB c img eqD L γd WLb ∗
          etcd_dist.Skel.snapUB c L γd ss ∗
          etcd_dist.Skel.backendBSel c img eqD p L γd bkl Lk γr k0 Ir cfg false WLb) ∨
        ⌜err ≠ GoInterface.nil⌝ }} :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  etcd_dist.Skel.dataU.bootstrapBackend_holdsB_Sel c img eqD p L cfg hdd hcl htrans hwb hdbo hT hR
    (wp_bootstrapBackendFirstSel (hG := ⟨G, Robust.atCtxD L⟩)) hEx
    (storage.BackendHooks.wp_OnPreCommitUnsafe (hG := ⟨G, Robust.atCtxD L⟩))
    (consistentIndex.wp_UnsafeSave (hG := ⟨G, Robust.atCtxD L⟩))
    (backend.batchTxBuffered.wp_UnsafePut (hG := ⟨G, Robust.atCtxD L⟩))
    (backend.batchTxBuffered.wp_UnsafeRange (hG := ⟨G, Robust.atCtxD L⟩))
    (schema.bucket.wp_ID (hG := ⟨G, Robust.atCtxD L⟩))
    (schema.bucket.wp_Name (hG := ⟨G, Robust.atCtxD L⟩))
    (schema.bucket.wp_IsSafeRangeBucket (hG := ⟨G, Robust.atCtxD L⟩)) WLb

end linkedDataBornSel

/-! ### Linked guarded fresh open through `Finalize` (`threshold := 2`) -/

section linkedGuardedFirstSel
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [HasExt reflectExt] [HasExt idIssueExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem backend.backend.wp_BatchTxG :
    backend.backend.BatchTx.specG (GF := GF) (hG := hG) :=
  backend.backend.BatchTx.wp_proofG

theorem backend.backend.wp_ReadTxG :
    backend.backend.ReadTx.specG (GF := GF) (hG := hG) :=
  backend.backend.ReadTx.wp_proofG

theorem backend.backend.wp_SizeInUseG :
    backend.backend.SizeInUse.specG (GF := GF) (hG := hG) :=
  backend.backend.SizeInUse.wp_proofG

theorem backend.readTx.wp_RLockG :
    backend.readTx.RLock.specG (GF := GF) (hG := hG) :=
  backend.readTx.RLock.wp_proofG

theorem backend.readTx.wp_RUnlockG :
    backend.readTx.RUnlock.specG (GF := GF) (hG := hG) :=
  backend.readTx.RUnlock.wp_proofG

theorem backend.readTx.wp_UnsafeRangeG :
    backend.readTx.UnsafeRange.specG (GF := GF) (hG := hG) :=
  backend.readTx.UnsafeRange.wp_proofG backend.baseReadTx.wp_UnsafeRange

theorem backend.readTx.wp_UnsafeRangeBLG :
    backend.readTx.UnsafeRange.specBLG (GF := GF) (hG := hG) :=
  backend.readTx.UnsafeRange.wp_proofBLG backend.baseReadTx.wp_UnsafeRange

theorem backend.batchTx.wp_safePendingG :
    backend.batchTx.safePending.specG (GF := GF) (hG := hG) :=
  backend.batchTx.safePending.wp_proofG

theorem backend.batchTx.wp_lockG :
    backend.batchTx.lock.specG (GF := GF) (hG := hG) :=
  backend.batchTx.lock.wp_proofG

theorem backend.batchTx.wp_LockOutsideApplyG :
    backend.batchTx.LockOutsideApply.specG (GF := GF) (hG := hG) :=
  backend.batchTx.LockOutsideApply.wp_proofG backend.wp_ValidateCalledOutSideApply backend.batchTx.wp_lockG

theorem backend.batchTxBuffered.wp_LockOutsideApplyG :
    backend.batchTxBuffered.LockOutsideApply.specG (GF := GF) (hG := hG) :=
  backend.batchTxBuffered.LockOutsideApply.wp_proofG backend.batchTx.wp_LockOutsideApplyG

theorem backend.batchTx.wp_UnsafeCreateBucketG :
    backend.batchTx.UnsafeCreateBucket.specG (GF := GF) (hG := hG) :=
  backend.batchTx.UnsafeCreateBucket.wp_proofG bbolt.Tx.wp_CreateBucketIfNotExists
    backend.zap.wp_Stringer backend.zap.wp_Error backend.zap.Logger.wp_Fatal

theorem backend.batchTxBuffered.wp_UnsafeCreateBucketG :
    backend.batchTxBuffered.UnsafeCreateBucket.specG (GF := GF) (hG := hG) :=
  backend.batchTxBuffered.UnsafeCreateBucket.wp_proofG backend.batchTx.wp_UnsafeCreateBucketG

theorem backend.batchTx.wp_UnlockG :
    backend.batchTx.Unlock.specG (GF := GF) (hG := hG) :=
  backend.batchTx.Unlock.wp_proofG

theorem backend.batchTx.wp_commitG [HasExt reflectExt] :
    backend.batchTx.commit.specG (GF := GF) (hG := hG) :=
  backend.batchTx.commit.wp_proofG bbolt.Tx.wp_Commit bbolt.Tx.wp_Stats
    backend.time.Duration.wp_Seconds backend.zap.wp_Error backend.zap.Logger.wp_Fatal backend.backend.wp_begin

theorem backend.batchTxBuffered.wp_unsafeCommitG [HasExt reflectExt] :
    backend.batchTxBuffered.unsafeCommit.specG (GF := GF) (hG := hG) :=
  backend.batchTxBuffered.unsafeCommit.wp_proofG bbolt.Tx.wp_Rollback backend.readTx.wp_reset
    backend.batchTx.wp_commitG backend.backend.wp_begin

theorem backend.batchTxBuffered.wp_commitG [HasExt reflectExt] :
    backend.batchTxBuffered.commit.specG (GF := GF) (hG := hG) :=
  backend.batchTxBuffered.commit.wp_proofG backend.readTx.wp_Lock backend.batchTxBuffered.wp_unsafeCommitG
    backend.readTx.wp_Unlock

theorem backend.batchTxBuffered.wp_UnlockG [HasExt reflectExt] :
    backend.batchTxBuffered.Unlock.specG (GF := GF) (hG := hG) :=
  backend.batchTxBuffered.Unlock.wp_proofG backend.readTx.wp_Lock backend.txWriteBuffer.wp_writeback
    backend.readTx.wp_Unlock backend.batchTxBuffered.wp_commitG backend.batchTx.wp_UnlockG

theorem backend.batchTxBuffered.wp_CommitAndStopG [HasExt reflectExt] :
    backend.batchTxBuffered.CommitAndStop.specG (GF := GF) (hG := hG) :=
  backend.batchTxBuffered.CommitAndStop.wp_proofG backend.batchTx.wp_lockG backend.batchTxBuffered.wp_commitG
    backend.batchTx.wp_UnlockG

theorem backend.backend.wp_runG [HasExt reflectExt] :
    backend.backend.run.specG (GF := GF) (hG := hG) :=
  backend.backend.run.wp_proofG backend.batchTx.wp_safePendingG backend.batchTx.wp_lockG
    backend.batchTxBuffered.wp_commitG backend.batchTx.wp_UnlockG backend.batchTxBuffered.wp_CommitAndStopG

theorem backend.backend.wp_CloseG :
    backend.backend.Close.specG (GF := GF) (hG := hG) :=
  backend.backend.Close.wp_proofG bbolt.DB.wp_Close

theorem backend.wp_newBackendInG [HasExt reflectExt] :
    backend.newBackend.specInG (GF := GF) (hG := hG) :=
  backend.newBackend.wp_proofInG backend.wp_newBoltLoggerZap backend.BackendConfig.wp_mmapSize
    backend.zap.wp_NewNop backend.zap.wp_String backend.zap.wp_Error backend.zap.Logger.wp_Panic
    backend.wp_newBatchTxBuffered backend.backend.wp_runG bbolt.wp_Open

theorem backend.wp_NewInG [HasExt reflectExt] :
    backend.New.specInG (GF := GF) (hG := hG) :=
  backend.New.wp_proofInG backend.wp_newBackendInG

theorem storage.wp_newBackendInG [HasExt reflectExt] :
    storage.newBackend.specInG (GF := GF) (hG := hG) :=
  storage.newBackend.wp_proofInG backend.wp_DefaultBackendConfig config.ServerConfig.wp_BackendPath
    zap.Logger.wp_Info zap.wp_Int' zap.wp_Duration backend.wp_NewInG

theorem storage.wp_OpenBackendInG [HasExt reflectExt] :
    storage.OpenBackend.specInG (GF := GF) (hG := hG) :=
  storage.OpenBackend.wp_proofInG config.ServerConfig.wp_BackendPath _root_.Perennial.time.wp_Now
    _root_.Perennial.time.wp_Since _root_.Perennial.time.wp_After zap.wp_String zap.wp_Duration
    zap.Logger.wp_Info storage.wp_newBackendInG

theorem schema.wp_CreateMetaBucketG [HasExt reflectExt] :
    schema.CreateMetaBucket.specG (GF := GF) (hG := hG) :=
  schema.CreateMetaBucket.wp_proofG backend.batchTxBuffered.wp_LockOutsideApplyG
    backend.batchTxBuffered.wp_UnsafeCreateBucketG backend.batchTxBuffered.wp_UnlockG
    schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket

theorem bootstrappedBackend.wp_CloseG :
    bootstrappedBackend.Close.specG (GF := GF) (hG := hG) :=
  bootstrappedBackend.Close.wp_proofG backend.backend.wp_CloseG

/-- Linked `bootstrapBackend.specFirstExistSelG` at `E_swap = ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN` and `rd = true`. -/
theorem wp_bootstrapBackendFirstSelG [HasExt reflectExt] :
    bootstrapBackend.specFirstExistSelG (GF := GF) (hG := hG)
      (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN) true := by
  intro _ _
  have hE : (↑applyN : CoPset) ⊆ ((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN :=
    etcd_dist.Skel.setBackend_masks.2.2
  have hMS : bootstrapBackend.metaSnap.lawAtG (GF := GF) true :=
    bootstrapBackend.metaSnap_rdTrueG backend.backend.wp_ReadTxG backend.readTx.wp_RLockG
      backend.readTx.wp_RUnlockG backend.readTx.wp_UnsafeRangeG backend.readTx.wp_UnsafeRangeBLG
      schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
  exact bootstrapBackend.wp_proofFirstExistSelG (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN) hE true
    config.ServerConfig.wp_BackendPath wp_NewConsistentIndex storage.wp_NewBackendHooksG
    storage.wp_OpenBackendInG consistentIndex.SetBackend.wp_proofNC backend.backend.wp_BatchTxG
    schema.wp_CreateMetaBucketG consistentIndex.wp_ConsistentIndex zap.Logger.wp_Info zap.wp_Uint64
    mvcc.api.mvccApi_mvccW_alloc_law_holds hMS backend.backend.wp_Size backend.backend.wp_SizeInUseG
    go_humanize.wp_Bytes zap.wp_Int64 zap.wp_String schema.wp_Validate zap.Logger.wp_Error zap.wp_Error
    backend.backend.wp_CloseG wp_syncBackendDir

/-- Linked `bootstrapBackend.specFirstExistSelGTM` at `E_swap = ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN` and `rd = true`. -/
theorem wp_bootstrapBackendFirstSelGTM [HasExt reflectExt] :
    bootstrapBackend.specFirstExistSelGTM (GF := GF) (hG := hG)
      (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN) true := by
  intro _ _
  have hE : (↑applyN : CoPset) ⊆ ((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN :=
    etcd_dist.Skel.setBackend_masks.2.2
  have hMS : bootstrapBackend.metaSnap.lawAtG_TM (GF := GF) true :=
    bootstrapBackend.metaSnap_rdTrueG_TM backend.backend.wp_ReadTxG backend.readTx.wp_RLockG
      backend.readTx.wp_RUnlockG backend.readTx.wp_UnsafeRangeG backend.readTx.wp_UnsafeRangeBLG
      schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
  exact bootstrapBackend.wp_proofFirstExistSelGTM (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN) hE true
    config.ServerConfig.wp_BackendPath wp_NewConsistentIndex storage.wp_NewBackendHooksG
    storage.wp_OpenBackendInG consistentIndex.SetBackend.wp_proofNC backend.backend.wp_BatchTxG
    schema.wp_CreateMetaBucketG consistentIndex.wp_ConsistentIndex zap.Logger.wp_Info zap.wp_Uint64
    mvcc.api.mvccApi_mvccW_alloc_law_holds hMS backend.backend.wp_Size backend.backend.wp_SizeInUseG
    go_humanize.wp_Bytes zap.wp_Int64 zap.wp_String schema.wp_Validate zap.Logger.wp_Error zap.wp_Error
    backend.backend.wp_CloseG wp_syncBackendDir

end linkedGuardedFirstSel

section linkedGuardedDataBornSel
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [HasExt reflectExt] [HasExt idIssueExt] [go.BasicIntoValInj]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-F, I-L. Linked `dataU.bootstrapBackend_holdsB_SelG` (`threshold := 2`):
discharges `wp_bootstrapBackendFirstSelG` and `storage.BackendHooks.wp_OnPreCommitUnsafeG` + standard hook
callees, leaving only `openCertBSelG` (stages `1 ≤ n` only; stage `n = 0` is proved) and `hEx`. -/
theorem wp_dataU_bootstrapBackend_holdsB_SelG [HasExt reflectExt]
    (c : etcd_dist.Skel.DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : etcd_dist.Skel.BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hdd : c.dd = cfg.DataDir') (hcl : p.cl = c.cl)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C)
    (hwb : p.N + 7 + bootWB ≤ backend.wbInit) (hdbo : storage.dbOpensOk)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; ThreadBoundLe GF (2 ^ 29))
    (hR : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; ReceiptBoundLe GF (2 ^ 60))
    (hEx : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
      EtcdGrove.bootstrapBackend.existHalfIff.law (GF := GF))
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
      etcd_dist.Skel.walLbF (P := etcd_dist.Skel.skelP) etcd_dist.Skel.walOf γf)
    [∀ γf j, Timeless (WLb γf j)] :
    letI : GooseLocalGS GF := Robust.atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ∀ (γd : GName) (ss : Loc) (Q : etcd_dist.Skel.DA → Unit → IProp GF) (lw γl : GName)
      (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗ ⌜bootCfgOk cfg⌝ ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos p.cl ∗ £ 3 ∗
        etcd_dist.Skel.isDataStoreUB c img eqD L γd WLb ∗ etcd_dist.Skel.snapUB c L γd ss ∗
        etcd_dist.Skel.openCertBSelG c L γd ∗
        etcd_dist.Skel.openLinkB c L (etcd_dist.Skel.writerLink (srvLink γr.raft.raft lw) γr k0 γl) γr k0 ∗
        (etcd_dist.Skel.writerLink (srvLink γr.raft.raft lw) γr k0 γl).B ∗ (∀ γB : backend.BNames, Ir γB) ∗
        Fs.osAUncX (L := Robust.atCtxD L) (fun d => iprop(etcd_dist.Skel.dataAbsU (GF := GF) γd (1 : Qp).half d ∗
          ⌜∀ D0, (d.db = some D0 ∨ d.pend = some D0) → etcd_dist.Skel.bkPreImageU D0⌝))
          (fun d _ => etcd_dist.Skel.dataAbsU (GF := GF) γd (1 : Qp).half (etcd_dist.Skel.openStep d)) Q
          etcd_dist.Skel.dataMB }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend)) (Val #cfg)) (Val #false))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        (⌜err = GoInterface.nil⌝ ∗ (∃ d, Q d ()) ∗ etcd_dist.Skel.isDataStoreOB c img eqD L γd WLb ∗
          etcd_dist.Skel.snapUB c L γd ss ∗
          etcd_dist.Skel.backendBSelG c img eqD p L γd bkl lw γl γr k0 Ir cfg WLb) ∨
        ⌜err ≠ GoInterface.nil⌝ }} :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  etcd_dist.Skel.dataU.bootstrapBackend_holdsB_SelG c img eqD p L cfg hdd hcl htrans hwb hdbo hT hR
    (wp_bootstrapBackendFirstSelG (hG := ⟨G, Robust.atCtxD L⟩)) hEx
    (storage.BackendHooks.wp_OnPreCommitUnsafeG (hG := ⟨G, Robust.atCtxD L⟩))
    (consistentIndex.wp_UnsafeSave (hG := ⟨G, Robust.atCtxD L⟩))
    (backend.batchTxBuffered.wp_UnsafePut (hG := ⟨G, Robust.atCtxD L⟩))
    (backend.batchTxBuffered.wp_UnsafeRange (hG := ⟨G, Robust.atCtxD L⟩))
    (schema.bucket.wp_ID (hG := ⟨G, Robust.atCtxD L⟩))
    (schema.bucket.wp_Name (hG := ⟨G, Robust.atCtxD L⟩))
    (schema.bucket.wp_IsSafeRangeBucket (hG := ⟨G, Robust.atCtxD L⟩)) WLb

/-- Linked pre-`Finalize` error-path `bootstrappedBackend.Close` over `backendBSelG`. -/
theorem wp_dataBorn_backendClose_wp_selG
    (c : etcd_dist.Skel.DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : etcd_dist.Skel.BackendPU GF) (L : GooseLocalGS GF)
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
      etcd_dist.Skel.walLbF (P := etcd_dist.Skel.skelP) etcd_dist.Skel.walOf γf) :
    letI : GooseLocalGS GF := Robust.atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ∀ (γd : GName) (bkl : Loc) (lw γl : GName) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF)
      (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        etcd_dist.Skel.isDataStoreOB c img eqD L γd WLb ∗
        etcd_dist.Skel.backendBSelG c img eqD p L γd bkl lw γl γr k0 Ir cfg WLb }}
      (App (Val (bkl @!! go.GoType.PointerType bootstrappedBackend.ty @!! go!"Close")) (Val #()))
    {{ RET #(); etcd_dist.Skel.isDataStoreOB c img eqD L γd WLb }} :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  etcd_dist.Skel.dataBorn.backendClose_wp_selG c img eqD p L
    (bootstrappedBackend.wp_CloseG (hG := ⟨G, Robust.atCtxD L⟩)) WLb

/-- Linked `dataBorn.finalize_wp_selG` releasing `backendBSelG` at `Finalize` into the exact ungated
`backendBSel ... true`. -/
theorem wp_dataBorn_finalize_wp_selG [HasExt reflectExt]
    (c : etcd_dist.Skel.DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : etcd_dist.Skel.BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
      etcd_dist.Skel.walLbF (P := etcd_dist.Skel.skelP) etcd_dist.Skel.walOf γf)
    [∀ γf j, Timeless (WLb γf j)] :
    letI : GooseLocalGS GF := Robust.atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ∀ (U : BootURLs) (c' s : Loc) (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bw : bootstrappedWAL)
      (γd : GName) (bkl : Loc) (lw γl : GName) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF),
    let Lk := etcd_dist.Skel.writerLink (srvLink γr.raft.raft lw) γr k0 γl;
    sto.backend' = bkl → bw.haveWAL' = false → bootGo.membersOk cfg U →
    bootGo.initMapOk U cfg.InitialClusterToken' → bc.nodeID' = bootGo.id cfg U →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        c' ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗ clusterBuilt bc.cl' U cfg ∗
        etcd_dist.Skel.isDataStoreOB c img eqD L γd WLb ∗
        etcd_dist.Skel.backendBSelG c img eqD p L γd bkl lw γl γr k0 Ir cfg WLb ∗
        etcd_dist.Skel.preFinB_U γd }}
      (App (App (Val (c' @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize")) (Val #cfg)) (Val #s))
    {{ (err : GoInterface), RET #err; c' ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗
        etcd_dist.Skel.isDataStoreOB c img eqD L γd WLb ∗ etcd_dist.Skel.finShotB_U γd ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ etcd_dist.Skel.backendBSel c img eqD p L γd bkl Lk γr k0 Ir cfg true WLb) ∨
         ⌜err = GoInterface.nil⌝ ∗ etcd_dist.Skel.backendBSel c img eqD p L γd bkl Lk γr k0 Ir cfg true WLb ∗
           ∃ be : Loc, bootClusterDone U cfg bc.cl' be ∗ etcd_dist.Skel.finB c p L γd bkl be Lk Ir cfg) }} :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  etcd_dist.Skel.dataBorn.finalize_wp_selG c img eqD p L cfg
    (bootstrappedCluster.wp_FinalizePr (hG := ⟨G, Robust.atCtxD L⟩)) WLb

/-- I-B, I-F, I-L. Linked `dataU.bootstrapBackend_holdsB_SelGFreshRt` (`threshold := 2`, `ciSavedFresh` +
`bootSeal gBoot 0` + `freshRtMeta`). -/
theorem wp_dataU_bootstrapBackend_holdsB_SelGFreshRt [HasExt reflectExt]
    (c : etcd_dist.Skel.DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : etcd_dist.Skel.BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hdd : c.dd = cfg.DataDir') (hcl : p.cl = c.cl)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C)
    (hwb : p.N + 7 + bootWB ≤ backend.wbInit) (hdbo : storage.dbOpensOk)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; ThreadBoundLe GF (2 ^ 29))
    (hR : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩; ReceiptBoundLe GF (2 ^ 60))
    (hEx : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
      EtcdGrove.bootstrapBackend.existHalfIff.law (GF := GF))
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
      etcd_dist.Skel.walLbF (P := etcd_dist.Skel.skelP) etcd_dist.Skel.walOf γf)
    [∀ γf j, Timeless (WLb γf j)] :
    letI : GooseLocalGS GF := Robust.atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ∀ (γd : GName) (ss : Loc) (Q : etcd_dist.Skel.DA → Unit → IProp GF) (lw γl : GName)
      (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        zapLoggerOk cfg.Logger' ∗ ⌜bootCfgOk cfg⌝ ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos p.cl ∗ £ 3 ∗
        etcd_dist.Skel.isDataStoreUB c img eqD L γd WLb ∗ etcd_dist.Skel.snapUB c L γd ss ∗
        etcd_dist.Skel.openCertBSelGFreshRt c L γd ∗
        etcd_dist.Skel.openLinkB c L (etcd_dist.Skel.writerLink (srvLink γr.raft.raft lw) γr k0 γl) γr k0 ∗
        (etcd_dist.Skel.writerLink (srvLink γr.raft.raft lw) γr k0 γl).B ∗ (∀ γB : backend.BNames, Ir γB) ∗
        Fs.osAUncX (L := Robust.atCtxD L) (fun d => iprop(etcd_dist.Skel.dataAbsU (GF := GF) γd (1 : Qp).half d ∗
          ⌜∀ D0, (d.db = some D0 ∨ d.pend = some D0) → etcd_dist.Skel.bkPreImageU D0⌝))
          (fun d _ => etcd_dist.Skel.dataAbsU (GF := GF) γd (1 : Qp).half (etcd_dist.Skel.openStep d)) Q
          etcd_dist.Skel.dataMB }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend)) (Val #cfg)) (Val #false))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        (⌜err = GoInterface.nil⌝ ∗ (∃ d, Q d ()) ∗ etcd_dist.Skel.isDataStoreOB c img eqD L γd WLb ∗
          etcd_dist.Skel.snapUB c L γd ss ∗
          etcd_dist.Skel.backendBSelGFreshRt c img eqD p L γd bkl lw γl γr k0 Ir cfg WLb) ∨
        ⌜err ≠ GoInterface.nil⌝ }} :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  etcd_dist.Skel.dataU.bootstrapBackend_holdsB_SelGFreshRt c img eqD p L cfg hdd hcl htrans hwb hdbo hT hR
    (wp_bootstrapBackendFirstSelGTM (hG := ⟨G, Robust.atCtxD L⟩)) hEx
    (storage.BackendHooks.wp_OnPreCommitUnsafeG (hG := ⟨G, Robust.atCtxD L⟩))
    (consistentIndex.wp_UnsafeSave (hG := ⟨G, Robust.atCtxD L⟩))
    (backend.batchTxBuffered.wp_UnsafePut (hG := ⟨G, Robust.atCtxD L⟩))
    (backend.batchTxBuffered.wp_UnsafeRange (hG := ⟨G, Robust.atCtxD L⟩))
    (schema.bucket.wp_ID (hG := ⟨G, Robust.atCtxD L⟩))
    (schema.bucket.wp_Name (hG := ⟨G, Robust.atCtxD L⟩))
    (schema.bucket.wp_IsSafeRangeBucket (hG := ⟨G, Robust.atCtxD L⟩)) WLb

/-- Linked pre-`Finalize` error-path `Close` over `backendBSelGFreshRt`. -/
theorem wp_dataBorn_backendClose_wp_selGFreshRt
    (c : etcd_dist.Skel.DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : etcd_dist.Skel.BackendPU GF) (L : GooseLocalGS GF)
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
      etcd_dist.Skel.walLbF (P := etcd_dist.Skel.skelP) etcd_dist.Skel.walOf γf) :
    letI : GooseLocalGS GF := Robust.atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ∀ (γd : GName) (bkl : Loc) (lw γl : GName) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF)
      (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        etcd_dist.Skel.isDataStoreOB c img eqD L γd WLb ∗
        etcd_dist.Skel.backendBSelGFreshRt c img eqD p L γd bkl lw γl γr k0 Ir cfg WLb }}
      (App (Val (bkl @!! go.GoType.PointerType bootstrappedBackend.ty @!! go!"Close")) (Val #()))
    {{ RET #(); etcd_dist.Skel.isDataStoreOB c img eqD L γd WLb }} :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  etcd_dist.Skel.dataBorn.backendClose_wp_selGFreshRt c img eqD p L
    (bootstrappedBackend.wp_CloseG (hG := ⟨G, Robust.atCtxD L⟩)) WLb

/-- Linked `dataBorn.finalize_wp_selGFreshRt` releasing `backendBSelGFreshRt` → `backendBSelFreshRt`. -/
theorem wp_dataBorn_finalize_wp_selGFreshRt [HasExt reflectExt]
    (c : etcd_dist.Skel.DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : etcd_dist.Skel.BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
      etcd_dist.Skel.walLbF (P := etcd_dist.Skel.skelP) etcd_dist.Skel.walOf γf)
    [∀ γf j, Timeless (WLb γf j)] :
    letI : GooseLocalGS GF := Robust.atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    ∀ (U : BootURLs) (c' s : Loc) (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bw : bootstrappedWAL)
      (γd : GName) (bkl : Loc) (lw γl : GName) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF),
    let Lk := etcd_dist.Skel.writerLink (srvLink γr.raft.raft lw) γr k0 γl;
    sto.backend' = bkl → bw.haveWAL' = false → bootGo.membersOk cfg U →
    bootGo.initMapOk U cfg.InitialClusterToken' → bc.nodeID' = bootGo.id cfg U →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        c' ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗ clusterBuilt bc.cl' U cfg ∗
        etcd_dist.Skel.isDataStoreOB c img eqD L γd WLb ∗
        etcd_dist.Skel.backendBSelGFreshRt c img eqD p L γd bkl lw γl γr k0 Ir cfg WLb ∗
        etcd_dist.Skel.preFinB_U γd }}
      (App (App (Val (c' @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize")) (Val #cfg)) (Val #s))
    {{ (err : GoInterface), RET #err; c' ↦ bc ∗ s ↦ sto ∗ sto.wal' ↦ bw ∗
        etcd_dist.Skel.isDataStoreOB c img eqD L γd WLb ∗ etcd_dist.Skel.finShotB_U γd ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ etcd_dist.Skel.backendBSelFreshRt c img eqD p L γd bkl lw Lk γr k0 Ir cfg true WLb) ∨
         ⌜err = GoInterface.nil⌝ ∗ etcd_dist.Skel.backendBSelFreshRt c img eqD p L γd bkl lw Lk γr k0 Ir cfg true WLb ∗
           ∃ be : Loc, bootClusterDone U cfg bc.cl' be ∗ etcd_dist.Skel.finB c p L γd bkl be Lk Ir cfg) }} :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  etcd_dist.Skel.dataBorn.finalize_wp_selGFreshRt c img eqD p L cfg
    (bootstrappedCluster.wp_FinalizePr (hG := ⟨G, Robust.atCtxD L⟩)) WLb

end linkedGuardedDataBornSel

end EtcdGrove
end Perennial

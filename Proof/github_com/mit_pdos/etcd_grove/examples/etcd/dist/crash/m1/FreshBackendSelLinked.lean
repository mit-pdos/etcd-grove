/- Lean-first (no Rocq counterpart).
I-B, I-F, I-L. **Linked selected-owner fresh `bootstrapBackend(cfg, false)`** (`wp_bootstrapBackendFirstSel`):
links `bootstrapBackend.wp_proofFirstExistSel` against `Link.lean`, `storage.wp_OpenBackendIn`,
`consistentIndex.SetBackend.wp_proofNC`, and `bootstrapBackend.metaSnap_rdTrue` at
`E_swap = ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN` and `rd = true`, and plugs it into `dataU.bootstrapBackend_holdsB_Sel`.
Linking tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootstrapBackendFirstSel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornBackendSel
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
theorem wp_bootstrapBackendFirstSel :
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
theorem wp_dataU_bootstrapBackend_holdsB_Sel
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

end EtcdGrove
end Perennial

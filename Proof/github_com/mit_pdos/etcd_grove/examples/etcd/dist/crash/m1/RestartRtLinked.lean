/- Lean-first (no Rocq counterpart).

**Slice B Cut 2 — Linked saved-CI (`ciSaved gBoot`) + `rtMeta` + `srvPrI` restart opener,
actual boot `SetRaftTerm` walk (`walFromSnapR_wpQS`), replay cursor, and first unchanged-index `UnsafeSave`**
(I-B, I-L, I-S, I-W, I-F, I-CU; codex-1 #92 7693740921, 7694043380, 7694157961, 7694287265).

Linking tier (companion to `RestartBackendSelLinked.lean`, leaving `RestartBackendSelLinked.lean` untouched):
* `wp_bootstrapBackendVseSelTM`: links `bootstrapBackend.wp_proofVseSelTM` + `recoverSnapshot.wp_proofVseSelTM`
  using `bootstrapBackend.metaSnap_rdTrue_TM`, `bootstrapBackend.metaRT0Q_real`, `consistentIndex.SetBackend.wp_proofNC`,
  `storage.wp_OpenBackendIn`, and `storage.wp_RecoverSnapshotBackendPrIn`.
* `obsInX_floorLast_rt`, `cmtLastLawR_stage_rt`, `writer_pending_commit_rt`: `pendingMd` commit laws at `rtMeta cl tag`
  (leaving `SrvLentFloor`, `SrvLentPending`, and `writerLink` completely untouched).
* `openCertBRRt`, `openCertBRRt_bootOpenLawRPTM`, `openCertBRRt_bootOpenLawRFPTM`: live-only restart opener laws at
  `ciSaved gBoot` + `rtMeta cl tag` + `srvPrI` + `ilCertI` (`openSeedHkI`), dropping the unprovable `openCertBRSel`
  and discharging `hooksOk` via `openSeed_hooksWriter_rtI`, `Pr` seed via `srvPrI_recv`, and zero-index rest image via
  `ilCertI_zero_restImgI`.
* `dataR.bootstrapBackend_holdsB_Rt`: full saved-CI + `rtMeta` + `srvPrI` restart opener on `restartDMBSel` (`pendingMd`),
  instantiating `TM0 := rtMeta γ.cl r`, `TMJ j := rtMeta γ.cl (some (uint.nat j))`, monotone `Q := fun _ _ => True`,
  and untouched `Lk := writerLink ...`.
* `X04.restart_backend_Rt`: member instantiation on `member`.
* `X04.restart_walFromSnap_Rt`: composes `X04.restart_backend_Rt` directly into `walFromSnapR_wpQS`, consuming
  `walR.rows.law`'s `srvRtCert γ.cl (metaIdx Dn) σ.hs.Term'` and `bootSeal gBoot (metaIdx Dn)` at the real
  `be.ci.SetRaftTerm(bwal.st.GetTerm())` via `wp_boot_setRaftTerm`.
* `X04.restart_replay_and_first_save_Rt`: takes the exact `gBoot`, `bootSeal gBoot (metaIdx Dn)`,
  `isCI cil γA.ci (ciSaved gBoot γ.cl γA)`, `rtMeta γ.cl tag`, and `srvPrI` from `X04.restart_walFromSnap_Rt`,
  carries the same `gBoot` and `bootSeal` through `rnMirrorA0_seed` → `wp_ready_set gBoot` →
  `wp_ci_get_unloaded_savedOpt gBoot`, and runs the first unchanged-index `UnsafeSave` (`ci_hook_runRt`)
  preserving `dsRt γ.cl tag`, `rtMeta γ.cl tag`, and `srvPrI`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartBackendSelLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SaveRtCert

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

/-! ### Part 1: Linked `bootstrapBackend.specVseSelTM` (with `bootCursor`/`ciSaved` and generic `TM0`/`TMJ`) -/

section linkedTM
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [HasExt reflectExt] [HasExt idIssueExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- Linked `bootstrapBackend.specVseSelTM` at `E_swap = ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN` and `rd = true`,
using `metaSnap_rdTrue_TM`, `SetBackend.wp_proofNC`, and `bootstrapBackend.metaRT0Q_real`. -/
theorem wp_bootstrapBackendVseSelTM (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WPre WPost PostEmpty : IProp GF) (PostPair : w64 × w64 → IProp GF) (Tk : w64 → IProp GF)
    (XE : Bool → IProp GF)
    (hVSE : wal.ValidSnapshotEntries.specVse (GF := GF) (hG := hG) cfg (fun b => iprop(WPre ∗ XE b))
      WPost PostEmpty PostPair Tk) :
    bootstrapBackend.specVseSelTM (GF := GF) (hG := hG) cfg (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN)
      WPre WPost PostEmpty PostPair Tk XE true := by
  intro _ _
  have hE : (↑applyN : CoPset) ⊆ ((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN :=
    etcd_dist.Skel.setBackend_masks.2.2
  have hMS : bootstrapBackend.metaSnap.lawAt_TM (GF := GF) true :=
    bootstrapBackend.metaSnap_rdTrue_TM backend.backend.wp_ReadTx backend.readTx.wp_RLock
      backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
      (backend.readTx.UnsafeRange.wp_proofBL backend.baseReadTx.wp_UnsafeRange) schema.bucket.wp_ID
      schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
  have hRS : recoverSnapshot.specVseSelTM (GF := GF) (hG := hG) cfg (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN)
      (fun b => iprop(WPre ∗ XE b)) WPost PostEmpty PostPair Tk :=
    recoverSnapshot.wp_proofVseSelTM cfg (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN) hE
      (fun b => iprop(WPre ∗ XE b)) WPost PostEmpty PostPair Tk
      config.ServerConfig.wp_WALDir hVSE wp_newestSnapshotEntry
      (fun [_] => go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.wp_proof)
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.wp_proof
      proto.CloneWalCs.wp_proof_linked raftpb.SnapshotMetadata.wp_GetIndexCC
      proto.SizeSnapshot.wp_proof_linked raftpb.ConfState.wp_String zap.wp_Uint64 zap.wp_Int'
      zap.wp_String zap.Logger.wp_Info storage.wp_RecoverSnapshotBackendPrIn
      consistentIndex.wp_SetBackend consistentIndex.SetBackend.wp_proofNC consistentIndex.wp_ConsistentIndex
  exact bootstrapBackend.wp_proofVseSelTM cfg (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN) hE
    WPre WPost PostEmpty PostPair Tk XE true
    config.ServerConfig.wp_BackendPath wp_NewConsistentIndex storage.wp_NewBackendHooks
    storage.wp_OpenBackendIn consistentIndex.SetBackend.wp_proofNC backend.backend.wp_BatchTx
    schema.wp_CreateMetaBucket consistentIndex.wp_ConsistentIndex zap.Logger.wp_Info zap.wp_Uint64
    mvcc.api.mvccApi_mvccW_alloc_law_holds
    hMS (bootstrapBackend.metaRT0Q_real backend.backend.wp_ReadTx backend.readTx.wp_RLock
      backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange schema.bucket.wp_ID schema.bucket.wp_Name
      schema.bucket.wp_IsSafeRangeBucket) hRS backend.backend.wp_Size backend.backend.wp_SizeInUse
    go_humanize.wp_Bytes zap.wp_Int64 zap.wp_String schema.wp_Validate zap.Logger.wp_Error
    zap.wp_Error backend.backend.wp_Close wp_syncBackendDir

end linkedTM

namespace etcd_dist
namespace Skel

open Perennial.EtcdGrove.Robust (atCtxD dataBkPath SDK)

/-! ### Part 2: `rtMeta` commit laws for `pendingMd` and `openCertBRRt` (at `ciSaved` + `rtMeta` + `srvPrI` + `ilCertI`) -/

section rtOpenLawsH
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go.BasicIntoValInj] [HasExt idIssueExt]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
include sem

/-- I-L, I-B. `obsInX_floorLast` at `rtMeta cl tag` (transporting via `obs_rtMeta`). -/
theorem obsInX_floorLast_rt
    (cl : Cluster) (tag : Option Nat) (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (P : BParams)
    (hP : ciKeys P) (W Ir : IProp GF) (Q : w64 → IProp GF) (Dn S : Data) (X : VData) :
    obsInX γB P W (batchLockInv (γ.withPh π) (rtMeta cl tag π γB P Ir Q)) S X ∗ srvFloorLast π.q Dn ⊢
      (⌜uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx S)⌝ ∗ srvFloorLast π.q S) ∗
        obsInX γB P W (batchLockInv (γ.withPh π) (rtMeta cl tag π γB P Ir Q)) S X ∗
        dsRt cl tag S := by
  iintro ⟨Ho, Hlast⟩
  have he := obs_rtMeta cl tag (γ.withPh π) π γB P hP W Ir Q S X
  icases he.1 $$ Ho with ⟨Ho, #Hds⟩
  icases obsInX_floorLast cl γ π γB P hP W Ir Q Dn S X $$ [Ho Hlast] with ⟨⟨%hle, #Hnew⟩, Ho, -⟩
  · iframe Ho Hlast
  ihave Ho' := he.2 $$ [Ho]
  · iframe Ho Hds
  iframe Hnew Ho' Hds
  ipureintro; exact hle

/-- I-L, I-B. `cmtLastLawR_stage` at `rtMeta c.cl tag` (preserving `liveStageR` at `rtMeta`). -/
theorem cmtLastLawR_stage_rt
    (c : DataNU) (γf γb : GName) (r tag : Option Nat) (γ : ApplyNames)
    (π : ApplyPhys) (γB : BNames) (P : BParams) (hP : ciKeys P) (W Ir : IProp GF)
    (Q : w64 → IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) :
    liveStageR c γb γB P W (batchLockInv (γ.withPh π) (rtMeta c.cl tag π γB P Ir Q)) Pr Hk ⊢
      cmtLastLawR γB P W (batchLockInv (γ.withPh π) (rtMeta c.cl tag π γB P Ir Q)) Pr
        (kbStageB c γf γb r) Hk (srvFloorLast π.q) := by
  unfold liveStageR cmtLastLawR
  iintro #Hst !> %Dl %Dn %S %X HK Hlast Ho HPr #Hh
  icases obsInX_floorLast_rt c.cl tag γ π γB P hP W Ir Q Dn S X $$ [Ho Hlast] with
      ⟨⟨%hle, #Hnew⟩, Ho, -⟩
  · iframe Ho Hlast
  imod kbStageB_step_obs c γf γb r Dl Dn S _
    iprop(obsInX γB P W (batchLockInv (γ.withPh π) (rtMeta c.cl tag π γB P Ir Q)) S X ∗ Pr (rbData P S))
    hle $$ HK [Ho HPr] [] with ⟨HK, Ho, HPr⟩
  · iframe Ho HPr
  · iintro %n Ha ⟨Ho, HPr⟩
    imod Hst $$ %S %X %n Hh Ha Ho HPr with ⟨Ha, Ho, HPr, Hd, Hpre⟩
    imodintro
    iframe Ha Ho HPr Hd Hpre
  imodintro
  iframe HK Hnew Ho HPr

/-- I-B, I-S, I-L. `writer_pending_commit` at `rtMeta c.γ.cl tag` (leaving `SrvLentPending` untouched). -/
theorem writer_pending_commit_rt
    (c : DataNU) (γc γb ρ : GName) (r tag : Option Nat)
    (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal) (hP : ciKeys bk.P)
    (Ir : IProp GF) (Q : w64 → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) [∀ S, Persistent (Hk S)] (Lk : TLink GF) (q : Qp)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path) :
    let Pk := batchLockInv (γ.withPh π) (rtMeta c.γ.cl tag π bk.γB bk.P Ir Q)
    inv applyN (consInv (γ.withPh π) TRow.triv Lk) ∗
      cmtLastLawR bk.γB bk.P (mvcc.api.mvccW bk.gx) Pk Pr (kbStageB c γc γb r) Hk (srvFloorLast π.q) ⊢
      cmtLastLawR bk.γB bk.P (mvcc.api.mvccW bk.gx) Pk Pr
        (fun Dl Dn => iprop(srvRetired ρ ∨
          (dghostVar π.wr (DFrac.own 1) false ∨
            ∃ πs : ApplyPhys, ⌜πs.mt = π.mt⌝ ∗ ghostVar γ.cur q πs) ∗ kbStageB c γc γb r Dl Dn))
        (fun S => iprop(Hk S ∨ applyRetired (γ.withPh π))) (srvFloorLast π.q) := by
  intro Pk
  have hd : (↑applyN : CoPset) ## ↑(dbNs path) := by
    unfold applyN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hc : (↑applyN : CoPset) ## ↑cmtN := by
    unfold applyN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hF : (↑applyN : CoPset) ⊆ (⊤ ∖ ↑bk.γB.db.ns) ∖ ↑cmtN := by
    rw [hns]
    intro p h
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full,
      fun e => hd p ⟨h, e⟩⟩, fun e => hc p ⟨h, e⟩⟩
  unfold cmtLastLawR
  iintro ⟨#Hi, #HL⟩ !> %Dl %Dn %S %X (#Hr | ⟨Hcu, HK⟩) Hlast Ho HPr #Hhook
  · icases obsInX_floorLast_rt c.γ.cl tag γ π bk.γB bk.P hP (mvcc.api.mvccW bk.gx) Ir Q Dn S X $$ [Ho Hlast] with
        ⟨⟨-, #Hnew⟩, Ho, -⟩
    · iframe Ho Hlast
    imodintro
    iframe Hnew Ho HPr
    ileft; iexact Hr
  iunfold obsInX at Ho
  icases Ho with ⟨Hw, Hb, Hrest⟩
  imod writer_pending_hook (γ.withPh π) TRow.triv Lk (rtMeta c.γ.cl tag π bk.γB bk.P Ir Q)
    (Hk S) _ hF q $$ Hi Hcu Hb Hhook with ⟨Hcu, Hb, #HH⟩
  ihave Ho : obsInX bk.γB bk.P (mvcc.api.mvccW bk.gx) Pk S X $$ [Hw Hb Hrest]
  · iunfold obsInX; iframe Hw Hb Hrest
  imod HL $$ %Dl %Dn %S %X HK Hlast Ho HPr HH with ⟨HK, #Hnew, Ho, HPr⟩
  imodintro
  iframe Hnew Ho HPr
  iright; iframe Hcu HK

/-- I-L. Freeze-certificate producer property at `ilCertI` (stronger restart rest-bucket invariant). -/
def srvHkRowPropI (P : BParams) (γr : ReadNames) (k0 : Nat) (m0 : w64)
    (Hk : Data → IProp GF) : Prop :=
  (⊢ iprop(□ (∀ (S : Data) (mm : MetaCI), ⌜metaIs S mm⌝ -∗
      □ ilCertI γr k0 (uint.nat m0) (rbData P S) mm.1 -∗ □ Hk S))) ∧
  (⊢ iprop(□ (∀ (st1 st' : BSess), ⌜hookLastStep st1 st'⌝ -∗ □ Hk st1.S -∗ □ Hk st'.S)))

theorem srvHkRowPropI_openSeedI
    (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams)
    (hH : storage.hooksParams P) (m0 : w64) (hm0 : m0 = π0.m0.1) (γB : BNames) :
    srvHkRowPropI (GF := GF) P γr k0 m0 (openSeedHkI γr k0 γA π0 P γB) := by
  subst hm0
  refine ⟨?_, ?_⟩
  · iintro !> %S %mm %hm #Hc !>
    have he : bkImage.metaIdxOf S = mm.1 := by rw [← metaIdx_of_metaIs hm]; rfl
    iunfold openSeedHkI; ileft; rw [he]; iexact Hc
  · iintro !> %st1 %st' %hs #H !>
    rcases hs with rfl | ⟨vb, rfl⟩
    · iexact H
    have hv : rbData P (st1.put mvcc.metaBI Perennial.EtcdGrove.schema.confStateKeyBytes vb false).S =
        rbData P st1.S := rbData_put_other st1 _ _ _ false hH.2.2.2.2
    have hi : bkImage.metaIdxOf
        (st1.put mvcc.metaBI Perennial.EtcdGrove.schema.confStateKeyBytes vb false).S =
        bkImage.metaIdxOf st1.S := by
      unfold bkImage.metaIdxOf; simp only [BSess.put]; rw [dget_put]
      have hk : Perennial.EtcdGrove.schema.confStateKeyBytes ≠ go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes := by decide
      simp [hk]
    iunfold openSeedHkI at H; iunfold openSeedHkI; rw [hv, hi]; iexact H

/-- I-L. Zero-index rest row from `ilCertI`: `uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S`. -/
theorem openSeedHkI_zero_restImgI
    (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys) (d : mvcc.KBReal)
    (γB : BNames) (S : Data) (hz : γr.raft.ai0 = W64 0) (h0 : uint.nat (metaIdx S) = 0) :
    ilCertI (GF := GF) γr k0 (uint.nat π0.m0.1) (rbData d.P S) (bkImage.metaIdxOf S) ⊢
      ⌜restImgI γr k0 [] S⌝ :=
  ilCertI_zero_restImgI γr k0 (uint.nat π0.m0.1) d S hz h0

end rtOpenLawsH

section rtOpenLaws
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-L, I-F. **Saved-CI + `rtMeta` + `srvPrI` + `ilCertI` restart opener certificate** (replacing
unprovable `openCertBRSel` on the saved-CI path): asks ONLY for `liveStageR` at `rtMeta c.cl tag`,
`srvPrI γr k0 π0.ls`, and `ilCertI` (where `obs_rtMeta` supplies `dsRt c.cl tag S` and `ilCertI_zero_restImgI`
supplies `uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S`). -/
def openCertBRRt (c : DataNU) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(□ ∀ (gBoot : GName) (tag : Option Nat) (γb : GName)
      (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
      (P : BParams) (W : IProp GF) (γA : ApplyNames) (π0 : ApplyPhys)
      (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
      (bh ci lgh : Loc) (γr : ReadNames) (k0 : Nat) (lw γl : GName) (D : backend.Data),
    bootClosed γb -∗
    ⌜ciKeys P ∧ storage.hooksParams P ∧ P.Wf ∧ P.limit = storage.openLimit cfg ∧
      metaIs D π0.m0 ∧
      γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧
      γr.kv.c0 = W64 0 ∧ γr.kv.lt.mt = c.γ.mt⌝ -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex -∗
    storage.isBackendHooks bh
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh -∗
    isCI ci γA.ci (ciSaved gBoot c.cl γA) -∗
    srvTermPos c.cl -∗
    inv applyN (consInv γA TRow.triv (writerLink (srvLink γr.raft.raft lw) γr k0 γl)) -∗
    srvRaftLogInv (GF := GF) γr.raft -∗
    kvInv (GF := GF) γr.raft γr.kv -∗
    □ (∀ (γB : BNames) (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) ={⊤}=∗
    □ (∀ γB : BNames,
      ⌜∃ path : GoString, γB.db.ns = dbNs path⌝ -∗
      liveStageR c γb γB P W
        (batchLockInv (γA.withPh (futPhys π0 γB)) (rtMeta c.cl tag (futPhys π0 γB) γB P (Ir γB) (Q γB)))
        (srvPrI γr k0 π0.ls)
        (fun S => ilCertI γr k0 (uint.nat π0.m0.1) (rbData P S) (bkImage.metaIdxOf S))))

instance openCertBRRt_persistent (c : DataNU) (L : GooseLocalGS GF) :
    Persistent (openCertBRRt (G := G) c L) := by
  unfold openCertBRRt; infer_instance

/-- I-B, I-L, I-F. **`openCertBRRt` gives `bootOpenLawRPTM` for `pendingMd`** at `ciSaved gBoot`,
`rtMeta c.cl tag`, `srvPrI`, and `openSeedHkI`:
* `hooksOk`: `openSeed_hooksWriter_rtI` (`SaveRtCert.lean`);
* `kbIcMR`: `srvFloor_open` + `cmtLastLawR_stage_rt` + `writer_pending_commit_rt`;
* `Pr` seed: `srvPrI_recv`. -/
theorem openCertBRRt_bootOpenLawRPTM
    (c : DataNU) (L : GooseLocalGS GF) (γc γb ρ : GName) (r tag : Option Nat) (q : Qp)
    (gic gout γt : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γr : ReadNames) (k0 : Nat) (lw γl : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (D : Data)
    (hOn : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF))
    (hSave : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; consistentIndex.UnsafeSave.spec (GF := GF))
    (hPut : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; backend.batchTxBuffered.UnsafePut.spec (GF := GF))
    (hUR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; backend.batchTxBuffered.UnsafeRange.spec (GF := GF))
    (hID : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.ID.spec (GF := GF))
    (hName : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.Name.spec (GF := GF))
    (hSafe : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.IsSafeRangeBucket.spec (GF := GF))
    (hQ : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b))
    (hlim : 0 < sint.Z (storage.openLimit cfg) ∧ sint.Z (storage.openLimit cfg) ≤ 2 ^ 57)
    (hfacts : γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0 ∧
      γr.kv.ch0 = apply.alarmChain true false false ∧ γr.kv.log0 = [[], []] ∧ γr.kv.lt.mt = c.γ.mt) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ openCertBRRt c L -∗ bootClosed γb -∗
      srvImageM (GF := GF) γr.raft.raft (metaIdx D) D -∗
      srvRaftLogInv (GF := GF) γr.raft -∗ kvInv (GF := GF) γr.raft γr.kv -∗
      bootOpenLawRPTM c.cl (fun gBoot γA => ciSaved gBoot c.cl γA) (rtMeta c.cl tag)
        (bootP (storage.openLimit cfg))
        (fun γA π0 => pendingMd c γc γb ρ r γA π0 q gic gout γt) D
        (writerLink (srvLink γr.raft.raft lw) γr k0 γl) Ir Q
        (fun γ => srvPrI γr k0 γ.ph.ls)
        (fun Hk => ∀ γB, srvHkRowPropI (GF := GF) (bootP (storage.openLimit cfg)) γr k0 (metaIdx D) (Hk γB)) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨hraft, hpre, hai0, hc0, hch0, hlog0, hmt⟩ := hfacts
  have hcl : γr.raft.raft.cl = c.cl := by rw [hraft]
  let kb0 : mvcc.KBReal := bootKB Classical.ofNonempty null 0 (storage.openLimit cfg)
  have hkbP0 : kb0.P = bootP (storage.openLimit cfg) := bootKB_P_eq _ _ _ _
  have hp0 := bootKB_P Classical.ofNonempty null 0 (storage.openLimit cfg) hlim.1 hlim.2
  obtain ⟨_, hP, hH, hWf, hlimEq, _⟩ := hp0
  rw [hkbP0] at hP hH hWf hlimEq
  iintro #Hcert #Hcl #Himg #Hlog #Hkv
  iunfold bootOpenLawRPTM
  iintro !> %gBoot %γA %π0 %gx %bh %ci %lgh %hm #Hp1 #Hp2 #Hp3 #Hp4 #Hbh #Hci #Htp #Hinv
  ihave #HQm : iprop(□ ∀ (γB : BNames) (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b) $$ []
  · iintro !> %γB; iapply hQ γB
  iunfold openCertBRRt at Hcert
  imod Hcert $$ %gBoot %tag %γb %cfg %(bootP (storage.openLimit cfg)) %(mvcc.api.mvccW gx) %γA %π0 %Ir %Q
      %bh %ci %lgh %γr %k0 %lw %γl %D Hcl [] Hp1 Hp2 Hp3 Hp4 Hbh Hci Htp Hinv Hlog Hkv HQm
    with #Hlive
  · ipureintro; exact ⟨hP, hH, hWf, hlimEq, hm, hraft, hpre, hai0, hc0, hmt⟩
  imodintro
  iexists openSeedHkI γr k0 γA π0 (bootP (storage.openLimit cfg))
  isplitr
  · ipureintro
    exact fun γB => srvHkRowPropI_openSeedI γr k0 γA π0 (bootP (storage.openLimit cfg)) hH
      (metaIdx D) (metaIdx_of_metaIs hm) γB
  isplitr
  · ihave #Hhk := openSeed_hooksWriter_rtI (gBoot := gBoot) tag hOn hSave hPut hUR hID hName hSafe
      γA π0 ci (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx) bh lgh hP hH γr k0 lw γl Ir Q hQ
      $$ [Hp1 Hp2 Hp3 Hp4 Hbh Hci Htp Hinv Hlog]
    · rw [hcl]; iframe Hp1 Hp2 Hp3 Hp4 Hbh Hci Htp Hinv Hlog
    iExactEq Hhk; rw [hcl]
  isplitr
  · iintro !> %i0 %γB Hq
    imodintro
    ihave ⟨Hq, #Hlast0⟩ := srvFloor_open π0.q D π0.m0 hm $$ Hq
    iframe Hq
    isimp only [pendingMd, BModeF.at, kbIcMR]
    iexists srvFloorLast π0.q
    isplitr; · ipureintro; intro _; infer_instance
    isplitl; · iexact Hlast0
    iintro !> ⟨%path, %hns⟩
    ihave #Hst := Hlive $$ %γB []
    · ipureintro; exact ⟨path, hns⟩
    ihave #Hlaw0 := cmtLastLawR_stage_rt c γc γb r tag γA (futPhys π0 γB) γB (bootP (storage.openLimit cfg)) hP
      (mvcc.api.mvccW gx) (Ir γB) (Q γB) (srvPrI γr k0 π0.ls)
      (fun S => ilCertI γr k0 (uint.nat π0.m0.1) (rbData (bootP (storage.openLimit cfg)) S) (bkImage.metaIdxOf S)) $$ Hst
    let bk : mvcc.KBReal := bootKB γB null gx (storage.openLimit cfg)
    have hbkP : bk.P = bootP (storage.openLimit cfg) := bootKB_P_eq γB null gx (storage.openLimit cfg)
    have hP' : ciKeys bk.P := by rw [hbkP]; exact hP
    have hns' : bk.γB.db.ns = dbNs path := hns
    ihave #Hinv' : inv applyN (consInv (GF := GF) (γA.withPh (futPhys π0 γB)) TRow.triv
        (writerLink (srvLink γr.raft.raft lw) γr k0 γl)) $$ []
    · iExactEq Hinv; rfl
    ihave #Hlaw0' : cmtLastLawR bk.γB bk.P (mvcc.api.mvccW bk.gx)
        (batchLockInv (γA.withPh (futPhys π0 γB)) (rtMeta c.γ.cl tag (futPhys π0 γB) bk.γB bk.P (Ir γB) (Q γB)))
        (srvPrI γr k0 π0.ls) (kbStageB c γc γb r)
        (fun S => ilCertI γr k0 (uint.nat π0.m0.1) (rbData bk.P S) (bkImage.metaIdxOf S))
        (srvFloorLast (futPhys π0 γB).q) $$ []
    · rw [hbkP]; iExactEq Hlaw0; rfl
    ihave #Hlaw1 := writer_pending_commit_rt c γc γb ρ r tag γA (futPhys π0 γB) bk hP' (Ir γB) (Q γB)
      (srvPrI γr k0 π0.ls)
      (fun S => ilCertI γr k0 (uint.nat π0.m0.1) (rbData bk.P S) (bkImage.metaIdxOf S))
      (writerLink (srvLink γr.raft.raft lw) γr k0 γl) q path hns' $$ [$Hinv' $Hlaw0']
    rw [← hbkP]
    iExactEq Hlaw1; rfl
  · iintro !> %γB Hls
    have hmi : metaIdx D = π0.m0.1 := metaIdx_of_metaIs hm
    rw [← hkbP0]
    iapply srvPrI_recv γr k0 kb0 D π0.m0.1 π0.ls hpre hai0 hc0 hch0 hlog0
    rw [← hmi]
    iframe Himg Hlog Hkv Hls

theorem openCertBRRt_bootOpenLawRFPTM
    (c : DataNU) (L : GooseLocalGS GF) (γc γb ρ : GName) (r tag : Option Nat) (q : Qp)
    (gic gout γt : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γr : ReadNames) (k0 : Nat) (lw γl : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (D : Data)
    (hOn : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF))
    (hSave : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; consistentIndex.UnsafeSave.spec (GF := GF))
    (hPut : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; backend.batchTxBuffered.UnsafePut.spec (GF := GF))
    (hUR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; backend.batchTxBuffered.UnsafeRange.spec (GF := GF))
    (hID : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.ID.spec (GF := GF))
    (hName : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.Name.spec (GF := GF))
    (hSafe : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.IsSafeRangeBucket.spec (GF := GF))
    (hQ : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b))
    (hlim : 0 < sint.Z (storage.openLimit cfg) ∧ sint.Z (storage.openLimit cfg) ≤ 2 ^ 57)
    (hfacts : γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0 ∧
      γr.kv.ch0 = apply.alarmChain true false false ∧ γr.kv.log0 = [[], []] ∧ γr.kv.lt.mt = c.γ.mt) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ openCertBRRt c L -∗ bootClosed γb -∗
      srvImageM (GF := GF) γr.raft.raft (metaIdx D) D -∗
      srvRaftLogInv (GF := GF) γr.raft -∗ kvInv (GF := GF) γr.raft γr.kv -∗
      bootOpenLawRFPTM c.cl (fun gBoot γA => ciSaved gBoot c.cl γA) (rtMeta c.cl tag)
        (bootP (storage.openLimit cfg))
        (fun γA π0 _ => pendingMd c γc γb ρ r γA π0 q gic gout γt) D
        (writerLink (srvLink γr.raft.raft lw) γr k0 γl) Ir Q
        (fun γ => srvPrI γr k0 γ.ph.ls)
        (fun Hk => ∀ γB, srvHkRowPropI (GF := GF) (bootP (storage.openLimit cfg)) γr k0 (metaIdx D) (Hk γB)) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hcert #Hcl #Himg #Hlog #Hkv
  ihave #Hrp := openCertBRRt_bootOpenLawRPTM c L γc γb ρ r tag q gic gout γt cfg γr k0 lw γl Ir Q D
    hOn hSave hPut hUR hID hName hSafe hQ hlim hfacts $$ Hcert Hcl Himg Hlog Hkv
  iunfold bootOpenLawRPTM at Hrp
  iunfold bootOpenLawRFPTM
  iintro !> %gBoot %γA %π0 %gx %bh %ci %lgh %hm #H1 #H2 #H3 #H4 #H5 #H6 #H7 #H8
  imod Hrp $$ %gBoot %γA %π0 %gx %bh %ci %lgh %hm H1 H2 H3 H4 H5 H6 H7 H8 with ⟨%Hk, %hHk, #Hhk, #Hkb, #Hsd⟩
  imodintro
  iexists Hk
  iframe Hhk Hsd
  isplitr; · ipureintro; exact hHk
  iintro !> %_ %i0 %γB Hq
  iapply Hkb $$ %i0 %γB Hq

end rtOpenLaws

/-! ### Part 3: Saved-CI + `rtMeta` + `srvPrI` restart opener (`dataR.bootstrapBackend.specRtQ` and `holdsB_Rt`) -/

section specRtQSec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go.BasicIntoValInj] [HasExt idIssueExt] [HasExt idIssueExt]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-L, I-S, I-W, I-F. Restart backend contract at `ciSaved gBoot`, `rtMeta γ.cl tag`,
`srvPrI`, and `srvHkRowPropI` (returning `bootBackendRowsRXQS` + `bootBackendNewInQTM` directly for `walFromSnapR_wpQS`). -/
abbrev dataR.bootstrapBackend.specRtQ
    (R : ImgR GF) (W : RestartWI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (γ : SrvRaft) (k0 : Nat) (S : GName → GName → IProp GF) (rd : Bool) (q : Qp)
    (Qd : ApplyNames → GName → GName → BNames → Fs.Ino → backend.Data → IProp GF) : Prop :=
  letI : GooseLocalGS GF := hG.goose_localGS
  ∀ (ρo : ReqNames) (N : Nat) (γw γd γf lw γl : GName) (Ir : backend.BNames → IProp GF),
    N + 7 + bootWB ≤ backend.wbInit →
    let Lk : TLink GF := writerLink (srvLink γ lw) (readNamesAt γ ρo) k0 γl
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        ⌜bootCfgOk cfg ∧ cfg.UnsafeNoFsync' = false ∧ storage.dbOpensOk⌝ ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos γ.cl ∗
        ⌜RestartTmp.kvPin γ ρo.rd.kv⌝ ∗ □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗ □ kvInv ⟨γ, [], W64 0⟩ ρo.rd.kv ∗
        £ 8 ∗ S γd γf ∗ R.CodeW hG.goose_localGS γw γf ∗ □ W.sdAt γw γd γf ∗
        memberReceipt R hG.goose_localGS γw γd ∗ Lk.B ∗ □ (∀ γB : backend.BNames, Ir γB) }}
      (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        ⌜err ≠ GoInterface.nil⌝ ∨
        (⌜err = GoInterface.nil⌝ ∗ R.CodeW hG.goose_localGS γw γf ∗
          ∃ (gBoot : GName) (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal)
            (Dn : backend.Data) (i0 : Fs.Ino) (r : Option Nat) (so : Option SnapC)
            (A : List EntryModel) (u : Bool) (Hk : backend.Data → IProp GF),
            bkl ↦ bk ∗ ⌜bk.beExist' = true ∧ bootBackendDataR γA Dn ∧ γA.m0.1 = metaIdx Dn⌝ ∗
            snapOptCC bk.snapshot' (DFrac.own 1) so ∗ ⌜recoveredSnapShape so⌝ ∗
            □ (W.newestR γw (snapPairOf (so.map SnapC.model)) ∨ W.tornR γw) ∗
            ⌜uint.nat (snapPairOf (so.map SnapC.model)).1 ≤ uint.nat (metaIdx Dn)⌝ ∗
            backend.wbTok d.γB ∗
            bootBackendRowsRXQS cfg bk gBoot (rtMeta γ.cl r) γA q cil d γ.cl
              (∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)
              (Lk := Lk) (rd := rd) ∗
            bootBackendNewInQTM (rtMeta γ.cl r) N γA d Dn (some i0) (Ir := Ir)
              (Pr := srvPrI (readNamesAt γ ρo) k0 γA.ph.ls) (Hk := Hk) ∗
            ⌜srvHkRowPropI d.P (readNamesAt γ ρo) k0 γA.m0.1 Hk⌝ ∗
            bootMetaAtRT0Q γA d.γB d.P d.be bk.be' ∗
            □ RestartTmp.dbCert γ r Dn ∗
            (□ ∀ j, ⌜r = some j⌝ → R.WLb hG.goose_localGS γf j ∨ ImgR.NRB R hG.goose_localGS γf) ∗
            □ R.SD hG.goose_localGS γd γf (uint.nat (metaIdx Dn)) ∗
            ⌜uint.nat (metaIdx Dn) = A.length ∧ imageRestAtOn ρo.rd.kv γ.boot (metaIdx Dn) A A Dn ∧
              imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) ∧
              claimNum (backend.dget Dn go_etcd_io.etcd.server.v3.storage.schema.metaName
                go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρo.rd.kv A ∧
              (∀ f, ((restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem.lookup f).map
                  apply.MemberM.peerURLs =
                ((memBoot (γ.boot.take (min (uint.nat (metaIdx Dn)) γ.boot.length))).lookup f).map
                  apply.MemberM.peerURLs) ∧
              membership.allVoters (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem ∧
              clusterVerLogOk A ∧
              membership.clusterImageOk (restModel (W64 0) γ.boot A).bk
                (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx Dn)) γ.boot.length) A).mem ∧
              (∀ f, ((restModel (W64 0) γ.boot A).mem.lookup f).map apply.MemberM.peerURLs =
                ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs)⌝ ∗
            srvRLogLb ⟨γ, [], W64 0⟩ A ∗
            mvcc.api.mvccImage Dn (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u ∗
            (⌜metaIdx Dn = W64 0⌝ ∨ srvCIPair γ.cl (metaIdx Dn) (metaTermOf Dn)) ∗
            (∃ mb, confAt γ.cl (uint.nat (metaIdx Dn)) mb ∗ confRowW γ.cl (metaIdx Dn) Dn mb) ∗
            Qd γA γd γf d.γB i0 Dn) }}

end specRtQSec

section holdsBRt
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go.BasicIntoValInj] [HasExt idIssueExt] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-L, I-S, I-W, I-F. **Saved-CI + `rtMeta` + `srvPrI` restart opener on `restartDMBSel`**:
no `openCertBRSel`, no changes to `writerLink`, `Q := fun _ _ => True` (monotone). -/
theorem dataR.bootstrapBackend_holdsB_Rt
    (R : ImgR GF) (W : RestartWI GF) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop)
    (WLb : GooseLocalGS GF → GName → Nat → IProp GF)
    [∀ L γf j, Timeless (WLb L γf j)]
    (γ0 γ : SrvRaft) (k0 : Nat) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (rd : Bool)
    (hdd : c.dd = cfg.DataDir') (hwne : cfg.DedicatedWALDir' ≠ [])
    (hγreg : { γ with reg := c.γ.reg } = c.γ)
    (hSD : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γd γf j, R.SD (atCtxD L) γd γf j = SDK (bkImage.srvSnapSd c.γsd γf) j)
    (hWLb : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γf j, WLb L γf j ⊢ R.WLb (atCtxD L) γf j ∨ ImgR.NRB R (atCtxD L) γf)
    (hWlbMono : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γf a b, a ≤ b → (WLb L γf b ⊢ WLb L γf a))
    (hImgEq : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; img L = srvImageM c.γ)
    (hMem : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γw γd, memberReceipt R (atCtxD L) γw γd ⊢ bornMember c L γd)
    (hWlbPost : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γw γf, R.CodeW (atCtxD L) γw γf ⊢ R.CodeW (atCtxD L) γw γf ∗
        □ (∀ p : w64 × w64, (W.newestR γw p ∨ W.tornR γw) -∗ WLb L γf (uint.nat p.1)))
    (hFloorNz : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γw γf, R.CodeW (atCtxD L) γw γf ⊢ R.CodeW (atCtxD L) γw γf ∗ floorNz γf)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C)
    (hso : storage.snapOpensOk)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ThreadBoundLe GF (2 ^ 29))
    (hR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ReceiptBoundLe GF (2 ^ 60))
    (hOn : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF))
    (hSave : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; consistentIndex.UnsafeSave.spec (GF := GF))
    (hPut : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; backend.batchTxBuffered.UnsafePut.spec (GF := GF))
    (hUR : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; backend.batchTxBuffered.UnsafeRange.spec (GF := GF))
    (hID : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.ID.spec (GF := GF))
    (hName : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.Name.spec (GF := GF))
    (hSafe : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; schema.bucket.IsSafeRangeBucket.spec (GF := GF))
    (hSpecVseTM : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γw γd γf,
        EtcdGrove.bootstrapBackend.specVseSelTM (GF := GF) cfg (((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN)
          iprop(W.sdAt γw γd γf ∗ R.CodeW (atCtxD L) γw γf)
          (R.CodeW (atCtxD L) γw γf)
          iprop(False)
          (fun s => iprop(□ (W.newestR γw s ∨ W.tornR γw)))
          (fun j => iprop(SDK (bkImage.srvSnapSd c.γsd γf) (uint.nat j) ∨ snapSaved c.γsd j))
          (fun b => iprop(⌜b = true⌝)) rd)
    (hEx : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      EtcdGrove.bootstrapBackend.existHalfIff.law (GF := GF))
    (hOpenCertRt : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; ⊢ openCertBRRt c L) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
      dataStoreB c img eqD L g γd γf (WLb L γf) ∗ □ bootClosed g.γb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
      (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ snapHB c L g ss)
    dataR.bootstrapBackend.specRtQ R W cfg γ k0 S rd (1 : Qp).half.half
      (selectedQd c img eqD WLb L rd) := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  haveI := hT
  haveI := hR
  have hγcl : c.γ.cl = γ.cl := by rw [← hγreg]
  have hγboot : c.γ.boot = γ.boot := by rw [← hγreg]
  have hγmt : c.γ.mt = γ.mt := by rw [← hγreg]
  dsimp only
  intro ρo N γw γd γf lw γl Ir hwb
  iintro %Φ ⟨#Hpkg, #Hz, %hcfg, Hfg, #Hvoff, #Htp, %hPin, #Hsrl, #Hkv, Hlc, HS, Hcw, #HsdAt, Hrcpt, HLB, #HIr⟩ HΦ
  let γr : ReadNames := readNamesAt γ ρo
  let γr' : ReadNames := { γr with raft := { γr.raft with raft := { γr.raft.raft with reg := c.γ.reg } } }
  have hraft' : γr'.raft.raft = c.γ := hγreg
  have eHlog : srvRaftLogInv (GF := GF) γr.raft ⊢ srvRaftLogInv (GF := GF) γr'.raft := BIBase.Entails.rfl
  ihave #Hsrl' := eHlog $$ Hsrl
  have eHkv : kvInv (GF := GF) γr.raft γr.kv ⊢ kvInv (GF := GF) γr'.raft γr'.kv := BIBase.Entails.rfl
  ihave #Hkv' := eHkv $$ Hkv
  have hlim : 0 < sint.Z (storage.openLimit cfg) ∧ sint.Z (storage.openLimit cfg) ≤ 2 ^ 57 :=
    ⟨hcfg.1.2.1, hcfg.1.2.2.1⟩
  have hfacts : γr'.raft.raft = c.γ ∧ γr'.raft.pre = [] ∧ γr'.raft.ai0 = W64 0 ∧ γr'.kv.c0 = W64 0 ∧
      γr'.kv.ch0 = apply.alarmChain true false false ∧ γr'.kv.log0 = [[], []] ∧ γr'.kv.lt.mt = c.γ.mt :=
    ⟨hraft', rfl, rfl, hPin.1, hPin.2.1, hPin.2.2.1, hPin.2.2.2.trans hγmt.symm⟩
  have hQtrue : ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ (iprop(True) : IProp GF) ==∗ True) :=
    fun _ => by iintro !> %_ %_ - -; imodintro; itrivial
  ihave #Hmem : bornMember c L γd $$ [Hrcpt]
  · iapply hMem γw γd $$ Hrcpt
  icases hWlbPost γw γf $$ Hcw with ⟨Hcw, #HwlPost⟩
  icases hFloorNz γw γf $$ Hcw with ⟨Hcw, #Hfz⟩
  icases HS with ⟨%g, %ss, #Hs, #HclB, Hv, ⟨%pv, Hpc⟩, Hsnap⟩
  obtain ⟨r, odb⟩ := pv
  iunfold snapHB at Hsnap
  icases Hsnap with ⟨%R0, %q, #HpR, Hq, -⟩
  ihave #Hs' := Hs
  iunfold dataStoreB at Hs'
  icases Hs' with ⟨-, ⟨%hg, %hfs, %hfit⟩, #Hh, -⟩
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrest, -⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, #Hab, -, %R', %M0, #HpR', -, #Hsi, -⟩
  ihave %eR := dataPin_agreeB g.γR R' R0 $$ HpR' HpR
  subst R'
  obtain ⟨cf, hcf⟩ := hfs
  haveI hneF : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne; rw [hS] at h1; exact h1
  have hlen : cfg.DataDir'.length < 2 ^ 60 := by rw [← hdd]; have := hfit.1; omega
  have hnf : cfg.UnsafeNoFsync' = false := hcfg.2.1
  icases (lc_split (n := 3) (m := 5)).1 $$ Hlc with ⟨HlcO, HlcR⟩
  icases (lc_split (n := 1) (m := 4)).1 $$ HlcR with ⟨Hlc1, HlcR1⟩
  icases (lc_split (n := 1) (m := 3)).1 $$ HlcR1 with ⟨HlcPin, HlcR2⟩
  icases (lc_split (n := 1) (m := 2)).1 $$ HlcR2 with ⟨Hlc2, HlcR3⟩
  icases (lc_split (n := 1) (m := 1)).1 $$ HlcR3 with ⟨Hlc3, Hlc4⟩
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod bornRestartEntry c img eqD L g γd γf (WLb L γf) R0 q r odb
    $$ Hnc Hs HclB Hv Hpc HpR Hq with ⟨Hnc, %js, %hs, %D0, ⟨%hfile, %hname, %hodb⟩, Hpc, #Hcert0, #HprovLb, #HpS, Hdbc, Hcp, Hv⟩
  subst hodb
  imod dbCertS_restartImgFacts c.γ γ ρo hγcl hγboot hγmt hPin r D0 $$ Hsrl Hkv Hcert0
    with ⟨#Hdb0, %A0, %u0, %hImg0, #HLb0, #Hmv0, #Hpair0, #Hconf0⟩
  obtain ⟨hD0ne, hm0, hLen0, hRest0, hSt0, hClm0, hAtP0, hAtV0, hCvl0, hCio0, hPurl0⟩ := hImg0
  imod dghostVar_alloc (GF := GF) false with ⟨%ρ0, Hl0⟩
  ihave Hl0 : srvLive ρ0 $$ [Hl0]
  · iunfold srvLive; iexact Hl0
  imod token_alloc (GF := GF) with ⟨%γo, Ho⟩
  imod mono_nat_own_alloc (GF := GF) (uint.nat (metaIdx D0)) with ⟨%γc, Hcap, -⟩
  let Out0 : Data → IProp GF := pendingOut ρ0 γc
  imod saved_pred_alloc (GF := GF) (fun x : Data × Data => kbStageIC c g.γb x.1 x.2)
    DFrac.discard DFrac.valid_discard with ⟨%gic, #Hgic⟩
  imod saved_pred_alloc (GF := GF) Out0 DFrac.discard DFrac.valid_discard with ⟨%gout, #Hgout⟩
  imod dghostVar_alloc (GF := GF) false with ⟨%ρ1, Hl1⟩
  ihave Hl1 : srvLive ρ1 $$ [Hl1]
  · iunfold srvLive; iexact Hl1
  imod ghostVar_alloc (GF := GF) (0 : Ino) with ⟨%γi0, Hi0pin⟩
  imod token_alloc (GF := GF) with ⟨%γo', Ho'⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γc', Hcap', -⟩
  let Out1 : Data → IProp GF := pendingOut ρ1 γc'
  imod saved_pred_alloc (GF := GF) (fun x : Data × Data => kbStageIC c g.γb x.1 x.2)
    DFrac.discard DFrac.valid_discard with ⟨%gic', #Hgic'⟩
  imod saved_pred_alloc (GF := GF) Out1 DFrac.discard DFrac.valid_discard with ⟨%gout', #Hgout'⟩
  imodintro
  iframe Hnc
  let Lk : TLink GF := writerLink (srvLink γ lw) γr k0 γl
  let md0 : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF := fun γ0 π0 =>
    pendingMd c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half gic gout γo
  let Qu0 : ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun γ0 _ _ =>
    iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ0)) ∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0))
  let Qc0 : ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun γ0 _ y =>
    iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ0)) ∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗
      onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js))
  let QcS : ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun γ0 _ y =>
    iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ0)) ∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗
      onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 js))
  let Qc0Out : ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun _ _ y =>
    iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ0)) ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗
      onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js))
  let QcSOut : ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun _ _ y =>
    iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ0)) ∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) ∗
      onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 js))
  let Qs : ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := Qc0Out
  have hnd : ∀ J, hs.cur !! go!"db" ≠ some (.dir J) := by
    intro J hJ
    rcases hfile with h | ⟨i, h⟩ <;> rw [h] at hJ <;> cases hJ
  isimp only [hdd] at HpS Hcp
  ihave HFx := existHalfPre_ofU cfg R0 js q hs (by rw [← hdd]; exact hfit) hnd $$ [Hcp Hdbc]
  · iframe Hos Hsi HpS Hcp Hdbc
  let Qtriv : DA → Unit → IProp GF := fun _ _ => iprop(False)
  ihave HnewF : iprop(bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs -∗
      £ 1 -∗ ∀ (γ0 : ApplyNames) (π0 : ApplyPhys),
      inv applyN (consInv γ0 TRow.triv Lk) -∗
      ghostVar γ0.cur (1 : Qp).half γ0.ph -∗
      dghostVar π0.wr (DFrac.own 1) false -∗
      ∀ (P : BParams) (W Pk : BNames → IProp GF),
        newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D0 (Qu0 γ0 π0) (Qc0 γ0 π0) P W Pk (md0 γ0 π0))
      $$ [Hv Hpc Hl0 Ho HlcO Hcap]
  · iintro Hpre HlcO1 %γ0 %π0 #Hinv0 Hcu0 Hwr0
    have hQu : ∀ y : Option (Nat × Nat × Ino) × Ino,
        ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ0)) ∗
        ghostVar g.γpv (1 : Qp).half (r, some D0) ∗
        ghostVar γ0.cur (1 : Qp).half γ0.ph ∗
        ((∃ d, Qtriv d ()) ∨ ⌜true = true ∧ (some D0 : Option Data) ≠ none⌝) ⊢ Qu0 γ0 π0 y := by
      intro _
      iintro ⟨Hv, Hp, Hcu, -⟩
      dsimp only [Qu0]; iframe Hv Hcu Hp
    ihave Hupd := bornOpenGlue_sel cfg c img eqD L g γd γf (WLb L γf) js hs r (some D0) D0
      γo γc ρ0 gic gout γ0 π0 Lk true Qtriv (Or.inl rfl) (Qu0 γ0 π0) (fun y => hQu y)
      $$ Hs Hinv0 Hv Hpc Hcu0 Hl0 Hwr0 Ho [HlcO HlcO1] Hcap [] []
    · iapply (lc_split (n := 3) (m := 1)).2; iframe HlcO HlcO1
    · iintro !> %hn; cases hn
    · iunfold bornClient; iright; isplitr; · ipureintro; exact ⟨rfl, by simp⟩
      iintro !>; iexact HclB
    ihave Hn0 := existHalfPre_openU cfg js hs (fun _ => iprop(True)) hfile $$ [Hpre]
    · isplitl [Hpre]; · iexact Hpre
      imodintro; itrivial
    ihave #Hlaws := writer_pending_laws c γc g.γb ρ0 r (γ0.withPh π0) (1 : Qp).half.half
    icases Hlaws with ⟨#Hst, #Hsy⟩
    dsimp only [md0, pendingMd]
    iapply dataOpen0KC cfg js hs D0 (pendingKB c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half) (fun _ _ => inferInstance)
      (kbStageIC c g.γb) Out0 gic gout γo (config.snapDirOf cfg.DataDir') hnf rfl
      (fun _ => iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ0)) ∗
        ghostVar γ0.cur (1 : Qp).half γ0.ph ∗ ghostVar g.γpv (1 : Qp).half (r, some D0)))
      (Qu0 γ0 π0) (Qc0 γ0 π0) (fun _ => .rfl)
      (fun y => by dsimp only [Qc0]; iintro ⟨⟨Hv, Hcu, Hp⟩, Hn⟩; iframe Hv Hcu Hp Hn)
      (fun _ => iprop(True))
    iframe Hn0 Hgic Hgout Hupd
    isplitr; · iExactEq Hst; rfl
    iExactEq Hsy; rfl
  -- Extract `srvImageM` AND `dsRt` for initial open directly from `dbCertS c.γ r D0`
  ihave #HopenC := hOpenCertRt
  ihave ⟨#Himg0M, #Hds0⟩ : iprop(srvImageM (GF := GF) γr'.raft.raft (metaIdx D0) D0 ∗ dsRt γ.cl r D0) $$ []
  · iunfold dbCertS at Hcert0
    icases Hcert0 with ⟨#Hi0, -, #Hds⟩
    isplitr
    · rw [hraft']; iunfold srvImageM; iexact Hi0
    · rw [← hγcl]; iexact Hds
  ihave #Hlaw0' := openCertBRRt_bootOpenLawRPTM c L γc g.γb ρ0 r r (1 : Qp).half.half gic gout γo cfg
    γr' k0 lw γl Ir (fun _ _ => iprop(True)) D0 hOn hSave hPut hUR hID hName hSafe hQtrue hlim hfacts $$
    HopenC HclB Himg0M Hsrl' Hkv'
  let PrI : ApplyNames → GMap GoString backend.BktData → IProp GF := fun γA => srvPrI γr k0 γA.ph.ls
  have hciP : ciKeys (bootP (storage.openLimit cfg)) := by
    have hp0 := bootKB_P Classical.ofNonempty null 0 (storage.openLimit cfg) hlim.1 hlim.2
    rw [bootKB_P_eq] at hp0; exact hp0.2.1
  have eLaw0 : bootOpenLawRPTM c.cl (fun gBoot γA => ciSaved gBoot c.cl γA) (rtMeta c.cl r)
      (bootP (storage.openLimit cfg)) md0 D0 (writerLink (srvLink γr'.raft.raft lw) γr' k0 γl) Ir
      (fun _ _ => iprop(True)) (fun γA => srvPrI (GF := GF) γr' k0 γA.ph.ls)
      (fun Hk => ∀ γB, srvHkRowPropI (GF := GF) (bootP (storage.openLimit cfg)) γr' k0 (metaIdx D0) (Hk γB)) ⊢
    bootOpenLawRPTM γ.cl (fun gBoot γA => ciSaved gBoot γ.cl γA) (rtMeta γ.cl r)
      (bootP (storage.openLimit cfg)) md0 D0 Lk Ir
      (fun _ _ => iprop(True)) PrI
      (fun Hk => ∀ γB, srvHkRowPropI (GF := GF) (bootP (storage.openLimit cfg)) γr k0 (metaIdx D0) (Hk γB)) := by
    change _ ⊢ _; rw [show c.cl = γ.cl from hγcl]; exact BIBase.Entails.rfl
  ihave #Hlaw0 := eLaw0 $$ Hlaw0'
  let bmJ : w64 → Data → ApplyNames → ApplyPhys → Fs.Ino → BModeF HasLC.hasLC GF := fun j _ γA πJ _ =>
    pendingMd c γc' g.γb ρ1 (some (uint.nat j)) γA πJ (1 : Qp).half.half gic' gout' γo'
  let QuJ : w64 → ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun j γA _ y =>
    iprop(⌜y.1 = none⌝ ∗
      ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1)) ∗
      (ghostVar γA.cur (1 : Qp).half.half.half γA.ph ∗
      ghostVar γA.cur (1 : Qp).half.half γA.ph ∗
      monoNatLbOwn γf (uint.nat j)) ∗
      onFs (iprop(∃ h : NamesH, ⌜h.cur !! go!"db" = some (.file y.2)⌝ ∗
        osNames (L := atCtxD L) js (.only [go!"db"]) (.own Qp.quarter) h)))
  let QcJ : w64 → ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun j γA _ y =>
    iprop(ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1)) ∗
      ghostVar γA.cur (1 : Qp).half.half.half γA.ph ∗
      ghostVar γA.cur (1 : Qp).half.half γA.ph ∗
      monoNatLbOwn γf (uint.nat j) ∗
      snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb L γf)) ∗
      □ WLb L γf (uint.nat j) ∗
      (∃ J' : Fs.Ino, onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare y.2 J')))
  let QcJOut : w64 → ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun j _ _ y =>
    iprop(ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1)) ∗
      monoNatLbOwn γf (uint.nat j) ∗
      snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb L γf)) ∗
      □ WLb L γf (uint.nat j) ∗
      (∃ J' : Fs.Ino, onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare y.2 J')))
  let QrJ : w64 → Data → Fs.Ino → IProp GF := fun j _ _ =>
    iprop(∃ i0' : Ino, ghostVar γi0 (1 : Qp).half i0' ∗
      ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none (uint.nat (metaIdx D0)) (γo, i0', r, γc) true (some ρ0)) ∗
      bornInstallReceipt c L γd j)
  let Rk : IProp GF := iprop(£ 1 ∗ £ 1 ∗ £ 1 ∗ £ 1)
  let Kp : IProp GF := iprop(srvLive ρ1 ∗ ghostVar γi0 1 (0 : Ino) ∗ token γo' ∗ monoNatAuthOwn γc' 1 0 ∗ £ 1)
  have hS := hSpecVseTM γw γd γf N γ.cl D0 (metaIdx D0, metaTermOf D0) Rk Lk Ir
    (fun _ _ => iprop(True))
    (rtMeta γ.cl r) (fun j => rtMeta γ.cl (some (uint.nat j)))
    PrI
    (fun Hk => ∀ γB, srvHkRowPropI (GF := GF) (bootP (storage.openLimit cfg)) γr k0 (metaIdx D0) (Hk γB))
    (bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs)
    md0 Qu0 Qc0 QcS Qc0Out QcSOut Qs Kp ((some D0 : Option Data) ≠ none)
    srvRowShare (some (1 : Qp).half)
    bmJ QuJ QcJ QcJOut QrJ PrI
    (fun j Hk => ∀ γB, srvHkRowPropI (GF := GF) (bootP (storage.openLimit cfg)) γr k0 j (Hk γB))
    (fun j D => dbCertS c.γ (some (uint.nat j)) D)
    hlen hwne hcfg.1 hwb trivial (by unfold fracRest srvRowShare; exact Qp.half_add_half 1)
    (fun π γB P Ir' Q' mm D0' hP' => rtMeta_hkData_metaIs γ.cl r π γB P Ir' Q' mm D0' hP')
    (bornExistHalf_trueR hEx cfg js hs D0 hname)
  iapply wp_ncfupd_post _ _ rfl
  wp_apply hS $$ [Hfg HFx HnewF Hcw HLB Hlc1 HlcPin Hlc2 Hlc3 Hl1 Hi0pin Ho' Hcap' Hlc4] as %bkl %err Hr
  · iframe Hfg HFx HnewF Hcw HsdAt HLB Hz Hvoff Htp
    isplitr; · ipureintro; exact hm0
    isplitr; · iexact Hlaw0
    isplitr
    · iintro !> %γ0 %π0 %W ⟨%hm', %hr', %hrs'⟩
      iapply snap_createR_rt γ.cl r γ0 π0 (bootP (storage.openLimit cfg)) D0 W hm' hr' hciP hrs' Lk Ir
        (fun _ _ => iprop(True)) (fun γB => PrI (γ0.withPh (futPhys π0 γB))) $$ Hds0
    isplitr
    · iintro %γ0 %π0
      ihave Hsf := bornRestart_syncFrames_sel cfg c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half gic gout γo js
        iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ0)) ∗
          ghostVar γ0.cur (1 : Qp).half γ0.ph ∗ ghostVar g.γpv (1 : Qp).half (r, some D0)) ⟨cf, hcf⟩
      isimp only [bootSyncLaw, md0, pendingMd, hcf] at Hsf
      dsimp only [bootSyncLaw, md0, pendingMd]
      simp only [hcf]
      iintro %y ⟨Hv, Hcu, Hpc, Hn⟩
      imod Hsf $$ %y [Hv Hcu Hpc Hn] with ⟨%n, Hlb, Hw⟩
      · iframe Hv Hcu Hpc Hn
      imodintro; iexists n; iframe Hlb
      iintro Hc
      icases Hw $$ Hc with ⟨⟨Hv, Hcu, Hpc⟩, Hn⟩
      dsimp only [QcS]
      iframe Hv Hcu Hpc Hn
    isplitr
    · iintro !> %γ0 %π0 %y Hy Hnc; imodintro; iframe Hnc Hy
    isplitr
    · iintro !> %γ0 %π0 %y ⟨Hv, Hpc, Hn⟩ Hnc
      dsimp only [Qs, Qc0Out]
      imodintro; iframe Hnc Hv Hpc
      isimp only [onFs_some hcf] at Hn
      isimp only [onFs_some hcf]
      iunfold nameAtFQJD at Hn
      icases Hn with ⟨%R1, %d1, %b1, %dq1, %qc1, %h1, %hp1, #Hi1, #Hs1, Hp1, Hcp1, Hn1, -⟩
      iunfold nameAtFQJ
      iexists R1, d1, b1, dq1, qc1, h1
      iframe Hi1 Hs1 Hp1 Hcp1 Hn1
      ipureintro; exact hp1
    isplitr
    · iintro !> %γ0 %π0 %γB %io %gx %Hk0 %b #Hinv0 Hout Hs0
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        iapply bornROpen_swap0 c img eqD L g γd γf (WLb L γf) js γo γc ρ0 gic gout r (some D0) γ0 π0 Lk
          ⟨W64 0, W64 0, W64 0, false⟩ (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB' => batchLockInv (γ0.withPh (futPhys π0 γB'))
            (rtMeta γ.cl r (futPhys π0 γB') γB' (bootP (storage.openLimit cfg)) (Ir γB') (fun _ => iprop(True))))
          cfg.UnsafeNoFsync'
          (fun y => iprop(ghostVar g.γpv (1 : Qp).half (r, some D0) ∗
            onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 js)))
          io (fun γB' => PrI (γ0.withPh (futPhys π0 γB'))) Hk0 $$ Hs Hinv0 Hout Hs0
      · simp only [↓reduceIte]
        iapply bornROpen_swap0 c img eqD L g γd γf (WLb L γf) js γo γc ρ0 gic gout r (some D0) γ0 π0 Lk
          ⟨W64 0, W64 0, W64 0, false⟩ (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB' => batchLockInv (γ0.withPh (futPhys π0 γB'))
            (rtMeta γ.cl r (futPhys π0 γB') γB' (bootP (storage.openLimit cfg)) (Ir γB') (fun _ => iprop(True))))
          cfg.UnsafeNoFsync'
          (fun y => iprop(ghostVar g.γpv (1 : Qp).half (r, some D0) ∗
            onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js)))
          io (fun γB' => PrI (γ0.withPh (futPhys π0 γB'))) Hk0 $$ Hs Hinv0 Hout Hs0
    isplitl [Hl1 Hi0pin Ho' Hcap' Hlc4]; · dsimp only [Kp]; iframe Hl1 Hi0pin Ho' Hcap' Hlc4
    isplitr
    · icases Hpair0 with (%h0 | #Hc)
      · ileft; ipureintro; exact h0
      · iright; iintro !>; iexact Hc
    isplitl [Hlc1 HlcPin Hlc2 Hlc3]; · dsimp only [Rk]; iframe Hlc1 HlcPin Hlc2 Hlc3
    isplitr
    · -- Uniform recovery wand (`uint.Z (metaIdx D0) < uint.Z p.1`, provenance `some (uint.nat p.1)`)
      iintro %p %i0 %γoB %P0 %W0 %Pk0 %γ0 %π0 %Hk0 ⟨%hlt, -, -⟩ #HinvA Htk #Hpp
        ⟨Hlc1, HlcPin, Hlc2, Hlc3⟩ ⟨Hl1, Hi0pin, Ho', Hcap', Hlc4⟩ #Htag Hout Hlc5 Hnc
      let γA := γ0.withPh (futPhys π0 γoB)
      isimp only [storage.openOutM, md0, pendingMd] at Hout
      icases Hout with ⟨#Hci, ⟨%oc, Hv, Hpc, Hname⟩, -⟩
      iunfold cmtInvKc at Hci
      icases Hci with ⟨-, -, -, -, -, -, #Hlast0⟩
      have hltN : uint.nat (metaIdx D0) < uint.nat p.1 := by
        dsimp only at hlt; have := uint_nat_eq (metaIdx D0); have := uint_nat_eq p.1; omega
      have hp_ne : p.1 ≠ W64 0 := by intro h0; rw [h0] at hltN; simp at hltN
      imod bornRestartTake_sel c img eqD L g γd γf (WLb L γf) js i0 γo γc ρ0 r D0
          (config.snapDirOf cfg.DataDir') htrans p.1 hltN
        $$ Hs HclB Hv Hpc [Hname] Htk Hlc1 HlcPin Hlc2 Hlc3 Hnc
        with ⟨Hnc, Hname, -, #HdirJ, %Dj, %js', %isrc, Hv, #Hip, #Hlit, #HimgJ, #HsvJ, Hheld⟩
      · iExactEq Hname; rfl
      isimp only [md0, pendingMd, BModeF.at, BMode.tagOf] at Htag
      ihave Hbp := dataBPathQU γoB.db (config.backendPathOf cfg.DataDir') i0 js $$ [Hname]
      · iframe Htag; iExactEq Hname; rfl
      ihave #HsrvJ : srvImageM c.γ p.1 Dj $$ []
      · rw [← hImgEq]; iexact HimgJ
      ihave #HonJ : srvImageOn c.γ p.1 Dj $$ []
      · iunfold srvImageM at HsrvJ; iexact HsrvJ
      icases srvImageOn_meta_ci c.γ p.1 Dj $$ HonJ with ⟨%hmJ, #HciJ⟩
      ihave %hliveJ := srvImageOn_dbLive c.γ p.1 Dj hp_ne $$ HonJ
      ihave #HonJγ : srvImageOn γ p.1 Dj $$ []
      · iapply srvImageOn_congr c.γ γ hγcl hγboot hγmt p.1 Dj $$ HonJ
      imod srvImageOn_confRowW γ p.1 Dj $$ [$Hsrl $HonJγ] with #HconfJγ
      ihave #HconfJ : iprop(∃ m : Membership, confAt c.γ.cl (uint.nat p.1) m ∗ confRowW c.γ.cl p.1 Dj m) $$ []
      · rw [hγcl]; iexact HconfJγ
      have hmiJ : metaIdx Dj = p.1 := metaIdx_of_metaIs hmJ
      have hidxJ : uint.nat p.1 = uint.nat (metaIdx Dj) := by rw [hmiJ]
      ihave #HcertJ := bornInstall_certificate c p.1 Dj hidxJ $$ [$HsrvJ $HconfJ]
      ihave #HdsJ : dsRt γ.cl (some (uint.nat p.1)) Dj $$ []
      · ihave #HcJ := HcertJ
        iunfold dbCertS at HcJ
        icases HcJ with ⟨-, -, #Hd⟩
        rw [← hγcl]; iexact Hd
      ihave #HwlJ : □ WLb L γf (uint.nat p.1) $$ []
      · iintro !>; iapply HwlPost $$ %p Hpp
      imod mono_nat_own_update (GF := GF) (γ := γc') (uint.nat (metaIdx Dj)) (Nat.zero_le _) $$ Hcap'
        with ⟨Hcap', #HcapLb'⟩
      ihave #HimgJM : srvImageM (GF := GF) γr'.raft.raft (metaIdx Dj) Dj $$ []
      · rw [hraft', hmiJ]; iunfold srvImageM; iexact HonJ
      ihave #HlawJ' := openCertBRRt_bootOpenLawRFPTM c L γc' g.γb ρ1 (some (uint.nat p.1)) (some (uint.nat p.1))
        (1 : Qp).half.half gic' gout' γo' cfg γr' k0 lw γl Ir (fun _ _ => iprop(True)) Dj
        hOn hSave hPut hUR hID hName hSafe hQtrue hlim hfacts $$
        HopenC HclB HimgJM Hsrl' Hkv'
      have eLawJ : bootOpenLawRFPTM c.cl (fun gBoot γA => ciSaved gBoot c.cl γA) (rtMeta c.cl (some (uint.nat p.1)))
          (bootP (storage.openLimit cfg)) (bmJ p.1 Dj) Dj (writerLink (srvLink γr'.raft.raft lw) γr' k0 γl) Ir
          (fun _ _ => iprop(True)) (fun γA => srvPrI (GF := GF) γr' k0 γA.ph.ls)
          (fun Hk => ∀ γB, srvHkRowPropI (GF := GF) (bootP (storage.openLimit cfg)) γr' k0 (metaIdx Dj) (Hk γB)) ⊢
        bootOpenLawRFPTM γ.cl (fun gBoot γA => ciSaved gBoot γ.cl γA) (rtMeta γ.cl (some (uint.nat p.1)))
          (bootP (storage.openLimit cfg)) (bmJ p.1 Dj) Dj Lk Ir
          (fun _ _ => iprop(True)) PrI
          (fun Hk => ∀ γB, srvHkRowPropI (GF := GF) (bootP (storage.openLimit cfg)) γr k0 p.1 (Hk γB)) := by
        change _ ⊢ _; rw [show c.cl = γ.cl from hγcl, hmiJ]; exact BIBase.Entails.rfl
      ihave #HlawJ := eLawJ $$ HlawJ'
      isimp only [hdd] at Hheld
      ihave Hheld' := storage.snapHeldQ_frame (snap.snapDBPath (config.snapDirOf cfg.DataDir') p.1)
          (1 : Qp).half js' (fun i' => iprop(⌜i' = isrc⌝)) (dbCertS c.γ (some (uint.nat p.1)) Dj)
        $$ [$Hheld $HcertJ]
      imodintro
      iframe Hnc Hpp
      iexists Dj, (1 : Qp).half, some (1 : Qp).half, js', (fun i' => iprop(⌜i' = isrc⌝))
      iframe Hheld'
      isplitr
      · ipureintro; exact ⟨by unfold fracRest; exact Qp.half_add_half 1, hso⟩
      isplitr; · ipureintro; exact hmJ
      isplitr; · rw [← hγcl]; iexact HciJ
      isplitr; · iexact HIr
      isplitr; · iintro %_; itrivial
      iintro %πJ ⟨%hπm, %hπrk, -, %hπrs⟩ HwrJ Hcu8 Hnc
      imod ghostVar_update i0 $$ Hi0pin with Hi0pin
      icases ghostVar_halves γi0 i0 $$ Hi0pin with ⟨Hi0a, Hi0b⟩
      ihave #Hlast0A : cmtInvLastR γoB P0 (W0 γoB) (Pk0 γoB) (Pk0 γoB) (PrI γA) i0
          (pendingKB c γc g.γb ρ0 r γA γA.ph (1 : Qp).half.half) γo (Hk0 γoB) $$ []
      · iExactEq Hlast0; rfl
      imod bornRestartRec_bundle_sel c img eqD L cfg g γd γf (WLb L γf) (hWlbMono γf) hdd hnf hImgEq
          γA πJ Lk γo γc ρ0 r i0 js js' isrc (uint.nat (metaIdx D0))
          γoB P0 (W0 γoB) (Pk0 γoB) (Pk0 γoB) (PrI γA) (Hk0 γoB)
          γo' γc' ρ1 gic' gout' p.1 Dj hliveJ hltN hg
        $$ Hs HclB HinvA Hcu8 Hl1 HwrJ Hv Hmem Hlast0A Hbp Hip Hlit HimgJ HsvJ HcertJ HdirJ HwlJ Hfz
          Ho' Hcap' HcapLb' Hgic' Hgout' Hlc4 Hlc5 with HbkRec
      imodintro
      iframe Hnc
      isplitr; · iexact HlawJ
      isplitr
      · iintro %W
        iapply snap_createR_rt γ.cl (some (uint.nat p.1)) γA πJ (bootP (storage.openLimit cfg)) Dj W
          (by rw [hπm]; exact hmJ) hπrk.symm hciP hπrs Lk Ir (fun _ _ => iprop(True))
          (fun γB' => PrI (γA.withPh (futPhys πJ γB'))) $$ HdsJ
      isplitl [HbkRec Hi0a Hi0b]
      · iintro %P %W %Pk
        ihave Hb := HbkRec $$ %P %W %Pk
        iunfold bkRecPartsQ at Hb
        iunfold bkRecPartsQ
        icases Hb with ⟨%J0, Hbp0, Hren0, Hopen0⟩
        iexists J0
        iframe Hbp0
        isplitl [Hren0 Hi0a]
        · iintro %D0' #Hrc #Hcl #Hst
          isimp only [md0, pendingMd, BModeF.at, BMode.tagOf] at Hrc
          ihave Hr := Hren0 $$ %D0' Hrc Hcl Hst
          iunfold renStep at Hr
          iunfold renStep
          icases Hr with (%hn | Hr)
          · ileft; ipureintro; exact hn
          iright
          isimp only [onFs_eq] at Hr
          isimp only [onFs_eq]
          iintro %R1 %d1 %bs %bt %i1 %old %h1 %hd1 %l1 %l2 %hp #Hb1 Hsrc Hdst HF
          ihave Hau := Hr $$ %R1 %d1 %bs %bt %i1 %old %h1 %hd1 %l1 %l2 %hp Hb1 Hsrc Hdst HF
          let A := iprop(osNames (L := atCtxD L) J0 (.only [bs]) (.own (fracPlus l1 (some (1 : Qp).half))) h1 ∗
            osNames (L := atCtxD L) J0 (.only [bt]) (.own (fracPlus l2 (some (1 : Qp).half))) hd1)
          let B := renFileOut (hG := hG) J0 J0 i1 (.only [bs]) (.only [bt]) bs bt h1 hd1
            (.own (fracPlus l1 (some (1 : Qp).half))) (.own (fracPlus l2 (some (1 : Qp).half)))
          let Qren := fun o => iprop(renFileOut (hG := hG) J0 J0 i1 (.only [bs]) (.only [bt]) bs bt h1 hd1
            (.own l1) (.own l2) o ∗
            (⌜o.isSome = true⌝ -∗
              ghostVar g.γv (1 : Qp).half
                (BornPh.running (some p.1) none (uint.nat (metaIdx D0)) (γo, i0, r, γc) true (some ρ0)) ∗
              bornInstallReceipt c L γd p.1))
          iapply osAUnc_coiter (L := atCtxD L) A B _ iprop(ghostVar γi0 (1 : Qp).half i0 ∗ osAUnc (L := atCtxD L) A B Qren osAuMask) osAuMask $$ [] [Hi0a Hau]
          · iintro !> ⟨Hi0a, Hau⟩
            ihave Hp := osAUnc_unfold (L := atCtxD L) A B Qren osAuMask $$ Hau
            unfold osAUncPre
            iintro Hnc
            imod Hp $$ Hnc with ⟨Hα, Hnc, Hcl⟩
            imodintro
            iframe Hα Hnc
            isplit
            · icases Hcl with ⟨Hab, -⟩
              iintro Hα
              imod Hab $$ Hα with Hau
              imodintro; dsimp only; iframe Hi0a Hau
            · icases Hcl with ⟨-, Hco⟩
              iintro %o Ho
              imod Hco $$ %o Ho with ⟨Hout, Hq⟩
              imodintro
              isplitl [Hout]; · iExactEq Hout; rfl
              iintro %ho
              icases Hq $$ %ho with ⟨Hv', #Hrec'⟩
              dsimp only [QrJ]
              iexists i0
              iframe Hi0a Hv' Hrec'
          · iframe Hi0a Hau
        · iintro %is Hfid Htag'
          iapply Hopen0 $$ %is [Hfid Hi0b] Htag'
          iunfold fileAtID at Hfid
          iunfold fileAtID
          isimp only [onFs_some hcf] at Hfid
          isimp only [onFs_some hcf]
          icases Hfid with ⟨Hnf, %i0', Hi0a, Hv', #Hrec'⟩
          icases ghostVar_agree γi0 _ _ _ _ $$ Hi0a Hi0b with %hi0eq
          subst i0'
          iframe Hnf Hv' Hrec'
      · iintro %is %i1 %γB2 %gxJ %HkJ Hout Hst8
        iapply bornRun_swap1 c img eqD L g γd γf (WLb L γf) (uint.nat p.1) γo' γc' ρ1 gic' gout'
          (some (uint.nat p.1)) γA πJ Lk ⟨metaIdx D0, metaIdx D0, W64 0, false⟩
          (config.backendPathOf cfg.DataDir') γB2 (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gxJ)
          (fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
            (rtMeta γ.cl (some (uint.nat p.1)) (futPhys πJ γB') γB' (bootP (storage.openLimit cfg)) (Ir γB') (fun _ => iprop(True))))
          cfg.UnsafeNoFsync'
          (fun y => iprop(monoNatLbOwn γf (uint.nat p.1) ∗
            snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb L γf)) ∗
            □ WLb L γf (uint.nat p.1) ∗
            (∃ J' : Fs.Ino, onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare y.2 J'))))
          i1 (fun γB' => PrI (γA.withPh (futPhys πJ γB'))) HkJ $$ Hs HinvA Hout Hst8
    isplitr; · iexact HIr
    iintro %_; itrivial
  -- Postcondition
  icases Hr with (%herr | ⟨%herr, Hcw, (⟨Hfalse, -⟩ | ⟨%p, #Hpp, %gBoot, %bk, %γA, %cil, %d, %Dn, Hbk, %hpp, ⟨%co, Hsn⟩, Hwb, Hbranch⟩)⟩)
  · iintro Hnc; imodintro; iframe Hnc; iapply HΦ; ileft; ipureintro; exact herr
  · iintro Hnc; iexfalso; iexact Hfalse
  obtain ⟨hbeF, hbeT, hbd, hdP⟩ := hpp
  have hbeTrue : bk.beExist' = true := by
    cases h : bk.beExist' with
    | false => exact absurd (hbeF h) hD0ne
    | true => rfl
  let so : Option SnapC := some ⟨none, some ⟨co, some p.1, some p.2, []⟩, []⟩
  have hpair_so : snapPairOf (so.map SnapC.model) = p := by
    simp [so, snapPairOf, SnapC.model, SnapMetaC.model]
  have hshape_so : recoveredSnapShape so := ⟨co, by simp [so, snapPairOf, SnapC.model, SnapMetaC.model]⟩
  ihave HsnapOpt : snapOptCC bk.snapshot' (DFrac.own 1) so $$ [Hsn]
  · iunfold snapOptCC; iexact Hsn
  icases Hbranch with (⟨⟨%hle, %hDn, %hγm0⟩, ⟨Hlc1, HlcPin, -, -⟩, -, %γ0, %π0, %i0, %Hk0, %hγA, Hrows, Hnew⟩ |
                       ⟨⟨%hlt, %hγm0⟩, #Hcert1, -, %γA0, %πJ, %Hk1, %is, %i1, %hγA, Hrows, Hnew⟩)
  · -- Kept arm (`uint.Z p.1 ≤ uint.Z (metaIdx D0)`, `Dn = D0`, `tag = r`)
    subst Dn
    iintro Hnc
    iunfold bootBackendRowsRXQS at Hrows
    icases Hrows with ⟨H1, H2, H3, #Hseal, H4, H5, H6, H7, H8, H9, H10, H11, #Hrt0, #H12, H13, H14, H15, H16, Hpath, H18⟩
    isimp only [hbeTrue, cond, storage.openOutM, md0, pendingMd] at Hpath
    icases Hpath with ⟨#Hci, ⟨%oc, Hv, Hpc, Hname⟩, -⟩
    ihave #Hguard : selectedWriterB c g.γb (γo, i0, r, γc) d.γB ρ0 γA $$ []
    · iunfold selectedWriterB
      iexists d.P, mvcc.api.mvccW d.gx,
        batchLockInv γA (rtMeta γ.cl r γA.ph d.γB d.P (Ir d.γB) (fun _ => iprop(True))),
        batchLockInv γA (rtMeta γ.cl r γA.ph d.γB d.P (Ir d.γB) (fun _ => iprop(True))),
        PrI γA, kbStageIC c g.γb, Hk0 d.γB, gic, gout
      iExactEq Hci; rw [hγA.1]; rfl
    imod bornROpen_runName_closed_sel c img eqD L g γd γf (WLb L γf) js i0 γo γc ρ0 r (some D0) D0
        (config.snapDirOf cfg.DataDir') htrans
      $$ Hs HclB Hv Hpc Hlc1 HlcPin [Hname] Hnc with ⟨Hnc, Hname, #Hfl, #Hdir, Hv⟩
    · iright; isplitr; · ipureintro; simp
      iExactEq Hname; rfl
    isimp only [md0, pendingMd, BModeF.at, BMode.tagOf] at Hnew
    iunfold bootBackendNewInMSelTM at Hnew
    icases Hnew with ⟨Hnk, Hck⟩
    iunfold backend.newPostKMIn at Hnk
    icases Hnk with ⟨Hnk1, #Hsc, Hnk3⟩
    ihave #Htag : tagIno d.γB.db (some i0) $$ []
    · iapply isStopChansM_tagInoR d.γB d.P _ _ d.be (some i0) (PrI γA) $$ Hsc
    ihave Hbp := dataBPathQU d.γB.db (config.backendPathOf cfg.DataDir') i0 js $$ [Hname]
    · iframe Htag; iExactEq Hname; rfl
    ihave HnewIn := bootBackendNewInQTM_of_MSelTM (rtMeta γ.cl r) N γA d D0 (some i0) Ir
      (fun _ _ => iprop(True)) (PrI γA) (Hk0 d.γB) $$ [Hnk1 Hnk3 Hck]
    · iunfold bootBackendNewInMSelTM; iframe Hck; iunfold backend.newPostKMIn; iframe Hnk1 Hsc Hnk3
    imodintro
    iframe Hnc
    iapply HΦ
    iright
    isplitr; · ipureintro; exact herr
    iframe Hcw
    iexists gBoot, bk, γA, cil, d, D0, i0, r, so, A0, u0, Hk0 d.γB
    iframe Hbk HsnapOpt Hwb HnewIn Hdb0 Hrt0 HLb0 Hmv0 Hpair0 Hconf0
    isplitr; · ipureintro; exact ⟨hbeTrue, hbd, by rw [hγm0]⟩
    isplitr; · ipureintro; exact hshape_so
    isplitr; · rw [hpair_so]; iexact Hpp
    isplitr
    · ipureintro; rw [hpair_so]; have := uint_nat_eq p.1; have := uint_nat_eq (metaIdx D0); omega
    isplitl [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H13 H14 H15 H16 Hbp H18]
    · iunfold bootBackendRowsRXQS
      iframe H1 H2 H3 Hseal H4 H5 H6 H7 H8 H9 H10 H11 Hrt0 H12 H13 H14 H15 H16 H18
      iexists js; iexact Hbp
    isplitr; · ipureintro; rw [hdP, hγm0]; exact hγA.2.2 d.γB
    isplitr
    · iintro !> %j %hrj
      isimp only [hrj] at HprovLb
      iapply hWLb
      iapply optLb_some (WLb L γf) j $$ HprovLb
    isplitr
    · rw [hSD]
      iintro !>
      iunfold Robust.SDK
      iright; iexists metaIdx D0
      isplitr; · ipureintro; rfl
      iintro !>; iunfold bkImage.srvSnapSd; iright; iexact Hfl
    isplitr
    · ipureintro; exact ⟨hLen0, hRest0, hSt0, hClm0, hAtP0, hAtV0, hCvl0, hCio0, hPurl0⟩
    iunfold selectedQd
    ihave %hbackend := H12
    ihave Hrd : ⌜γA.rd = rd⌝ $$ []
    · ipureintro; exact hbackend.2.2.2.2
    iframe Hrd
    iunfold selectedActive
    ihave Hclosed : iprop(∃ g' : DataGB, ⌜gnAtB g' γf⌝ ∗ bootClosed g'.γb) $$ []
    · iexists g; iframe HclB; ipureintro; exact hg
    iframe Hmem Hfz Hclosed
    iunfold selectedRunCode
    iframe Hfl Hdir
    iexists ρ0
    iexists g, uint.nat (metaIdx D0), (γo, i0, r, γc)
    iframe Hs Hv Hguard
    ipureintro; exact ⟨hg, rfl, Nat.le_refl _⟩
  · -- Recovery arm (`uint.Z (metaIdx D0) < uint.Z p.1`, `Dn = Dj`, `tag = some (uint.nat p.1)`)
    iintro Hnc
    iunfold bootBackendRowsRXQS at Hrows
    icases Hrows with ⟨H1, H2, H3, #Hseal, H4, H5, H6, H7, H8, H9, H10, H11, #Hrt0, #H12, H13, H14, H15, H16, Hpath, H18⟩
    isimp only [storage.openOutM, bmJ, pendingMd] at Hpath
    icases Hpath with ⟨#Hci1, ⟨%oc1, Hv1, #Hfl1, #Hdir1, #Hwl1, ⟨%J1, Hname1⟩⟩, -⟩
    ihave #Hguard : selectedWriterB c g.γb (γo', i1, some (uint.nat p.1), γc') d.γB ρ1 γA $$ []
    · iunfold selectedWriterB
      iexists d.P, mvcc.api.mvccW d.gx,
        batchLockInv γA (rtMeta γ.cl (some (uint.nat p.1)) γA.ph d.γB d.P (Ir d.γB) (fun _ => iprop(True))),
        batchLockInv γA (rtMeta γ.cl (some (uint.nat p.1)) γA.ph d.γB d.P (Ir d.γB) (fun _ => iprop(True))),
        PrI γA, kbStageIC c g.γb, Hk1 d.γB, gic', gout'
      iExactEq Hci1; rw [hγA.1]; rfl
    imod dbCertS_restartImgFacts c.γ γ ρo hγcl hγboot hγmt hPin (some (uint.nat p.1)) Dn
      $$ Hsrl Hkv Hcert1 with ⟨#Hdb1, %A1, %u1, %hImg1, #HLb1, #Hmv1, #Hpair1, #Hconf1⟩
    obtain ⟨-, hm1, hLen1, hRest1, hSt1, hClm1, hAtP1, hAtV1, hCvl1, hCio1, hPurl1⟩ := hImg1
    have hidx1 : metaIdx Dn = p.1 := metaIdx_of_metaIs (by rw [← hγm0]; exact hbd.1)
    isimp only [bmJ, pendingMd, BModeF.at, BMode.tagOf] at Hnew
    iunfold bootBackendNewInMSelTM at Hnew
    icases Hnew with ⟨Hnk, Hck⟩
    iunfold backend.newPostKMIn at Hnk
    icases Hnk with ⟨Hnk1, #Hsc1, Hnk3⟩
    ihave #Htag1 : tagIno d.γB.db (some i1) $$ []
    · iapply isStopChansM_tagInoR d.γB d.P _ _ d.be (some i1) (PrI γA) $$ Hsc1
    ihave Hbp := dataBPathQU d.γB.db (config.backendPathOf cfg.DataDir') i1 J1 $$ [Hname1]
    · iframe Htag1; iExactEq Hname1; rfl
    ihave HnewIn := bootBackendNewInQTM_of_MSelTM (rtMeta γ.cl (some (uint.nat p.1))) N γA d Dn (some i1) Ir
      (fun _ _ => iprop(True)) (PrI γA) (Hk1 d.γB) $$ [Hnk1 Hnk3 Hck]
    · iunfold bootBackendNewInMSelTM; iframe Hck; iunfold backend.newPostKMIn; iframe Hnk1 Hsc1 Hnk3
    imodintro
    iframe Hnc
    iapply HΦ
    iright
    isplitr; · ipureintro; exact herr
    iframe Hcw
    iexists gBoot, bk, γA, cil, d, Dn, i1, some (uint.nat p.1), so, A1, u1, Hk1 d.γB
    iframe Hbk HsnapOpt Hwb HnewIn Hdb1 Hrt0 HLb1 Hmv1 Hpair1 Hconf1
    isplitr; · ipureintro; exact ⟨hbeTrue, hbd, by rw [hγm0, hidx1]⟩
    isplitr; · ipureintro; exact hshape_so
    isplitr; · rw [hpair_so]; iexact Hpp
    isplitr; · ipureintro; rw [hpair_so, hidx1]; exact Nat.le_refl _
    isplitl [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H13 H14 H15 H16 Hbp H18]
    · iunfold bootBackendRowsRXQS
      iframe H1 H2 H3 Hseal H4 H5 H6 H7 H8 H9 H10 H11 Hrt0 H12 H13 H14 H15 H16 H18
      iexists J1; iexact Hbp
    isplitr; · ipureintro; rw [hdP, hγm0]; exact hγA.2 d.γB
    isplitr
    · iintro !> %j %hrj
      cases hrj
      iapply hWLb; iexact Hwl1
    isplitr
    · rw [hSD]
      iintro !>
      iunfold Robust.SDK
      iright; iexists metaIdx Dn
      isplitr; · ipureintro; rfl
      iintro !>; iunfold bkImage.srvSnapSd; iright; rw [hidx1]; iexact Hfl1
    isplitr
    · ipureintro; exact ⟨hLen1, hRest1, hSt1, hClm1, hAtP1, hAtV1, hCvl1, hCio1, hPurl1⟩
    iunfold selectedQd
    ihave %hbackend := H12
    ihave Hrd : ⌜γA.rd = rd⌝ $$ []
    · ipureintro; exact hbackend.2.2.2.2
    iframe Hrd
    iunfold selectedActive
    ihave Hclosed : iprop(∃ g' : DataGB, ⌜gnAtB g' γf⌝ ∗ bootClosed g'.γb) $$ []
    · iexists g; iframe HclB; ipureintro; exact hg
    iframe Hmem Hfz Hclosed
    iunfold selectedRunCode
    rw [hidx1]
    iframe Hfl1 Hdir1
    iexists ρ1
    iexists g, uint.nat p.1, (γo', i1, some (uint.nat p.1), γc')
    iframe Hs Hv1 Hguard
    ipureintro; exact ⟨hg, rfl, Nat.le_refl _⟩

end holdsBRt

/-! ### Part 4: Member-level linked saved-CI restart backend, boot `SetRaftTerm` walk (`walFromSnapR_wpQS`),
replay cursor (`wp_ready_set` + `wp_ci_get_unloaded_savedOpt`), and first unchanged-index `UnsafeSave` -/

section memberRt
open Iris.ProgramLogic Robustness Net etcdstart github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
open WalKeepR
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- I-B, I-L, I-S, I-W, I-F. **Member-level saved-CI + `rtMeta` + `srvPrI` restart backend opener**:
drops `openCertBRSel`, uses `wp_bootstrapBackendVseSelTM`, `openSeed_hooksWriter_rtI`, `srvPrI_recv`,
and returns `bootBackendRowsRXQS` (carrying `gBoot` and `bootSeal gBoot (metaIdx Dn)`) + `bootBackendNewInQTM`. -/
theorem restart_backend_Rt (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (r : GName)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hc : (member c d bl i (pinInputs a)).cfgOk cfg)
    (hso : storage.snapOpensOk)
    (hOpenCertRt : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ⊢ openCertBRRt (memberDataNU c d bl i) L) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let R := member c d bl i (pinInputs a)
    let C := memberDataNU c d bl i
    let γ := { c.γ with reg := r }
    let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
      dataStoreB C (image c d bl) sameImage L g γd γf (codeLbStar c d i (pinInputs a) L γf) ∗ □ bootClosed g.γb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
      (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ snapHB C L g ss)
    dataR.bootstrapBackend.specRtQ R (seamWI c d bl i L cfg) cfg γ c.γ.boot.length S true (1 : Qp).half.half
      (memberSelectedQd c d bl i a L) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hT : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by rw [ht]; unfold etcdThreads; omega⟩
  have hR : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at hb; omega⟩
  have hdd : (memberDataNU c d bl i).dd = cfg.DataDir' := hc.1.symm
  have hwne : cfg.DedicatedWALDir' ≠ [] := by rw [hc.2]; unfold srvWalDirOf; simp
  haveI : ∀ L' γf j, Timeless (codeLbStar c d i (pinInputs a) L' γf j) := fun L' γf => codeLbStar_timeless c d i a L' γf
  have hMem : ∀ γw γd, memberReceipt (member c d bl i (pinInputs a)) (atCtx L) γw γd ⊢
      bornMember (memberDataNU c d bl i) L γd := by
    intro γw γd
    iintro Hm
    iunfold memberReceipt at Hm
    icases Hm with ⟨%γr, %γc, %γt, %γa, #Hmi, #Hav⟩
    let R := member c d bl i (pinInputs a)
    iunfold bornMember
    iexists (R.RH (atCtx L) γw γr), (R.WH (atCtx L) γw), iprop(emp), iprop(emp), R.id, γw, γc, γt, γa
    isplitr
    · iExactEq Hmi; rfl
    iExactEq Hav; rfl
  have hWlbPost : ∀ γw γf, (member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf ⊢
      (member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf ∗
        □ (∀ p : w64 × w64, ((seamWI c d bl i L cfg).newestR γw p ∨ (seamWI c d bl i L cfg).tornR γw) -∗
          codeLbStar c d i (pinInputs a) L γf (uint.nat p.1)) := by
    intro γw γf
    iintro Hcw
    ihave Hcw' : codeW c d bl i L γw γf $$ [Hcw]
    · iExactEq Hcw; rfl
    icases codeW_newest_walLbF c d bl i L γw γf $$ Hcw' with ⟨Hcw', #Hnw⟩
    icases codeW_tornNR c d bl i L γw γf $$ Hcw' with ⟨Hcw', #Htn⟩
    isplitl [Hcw']
    · iExactEq Hcw'; rfl
    iintro !> %p (Hn | Ht)
    · isimp only [seamWI] at Hn
      iunfold codeLbStar; ileft; simp only [pinInputs]; iapply Hnw $$ %p Hn
    · isimp only [seamWI] at Ht
      iunfold codeLbStar; iright; dsimp only [nrBOf, memberNr]; iapply Htn $$ Ht
  have hFloorNz : ∀ γw γf, (member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf ⊢
      (member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf ∗ floorNz γf := by
    intro γw γf
    iintro Hcw
    ihave Hcw' : codeW c d bl i L γw γf $$ [Hcw]
    · iExactEq Hcw; rfl
    icases codeW_floorNz c d bl i L γw γf $$ Hcw' with ⟨Hcw', #Hfz⟩
    iframe Hfz
    iExactEq Hcw'; rfl
  have hWlbMono : ∀ γf j k, j ≤ k →
      (codeLbStar c d i (pinInputs a) L γf k ⊢ codeLbStar c d i (pinInputs a) L γf j) := by
    intro γf j k hjk
    dsimp only [codeLbStar, pinInputs]
    iintro (Hl | Hr)
    · ileft; iapply walLbF_mono walOf γf j k hjk $$ Hl
    · iright; iexact Hr
  have hSpecVseTM : ∀ γw γd γf,
      EtcdGrove.bootstrapBackend.specVseSelTM (GF := etcdDistGF) cfg (((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN)
        iprop((seamWI c d bl i L cfg).sdAt γw γd γf ∗ (member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf)
        ((member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf)
        iprop(False)
        (fun s => iprop(□ ((seamWI c d bl i L cfg).newestR γw s ∨ (seamWI c d bl i L cfg).tornR γw)))
        (fun j => iprop(SDK (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) (uint.nat j) ∨
          snapSaved (memberDataNU c d bl i).γsd j))
        (fun b => iprop(⌜b = true⌝)) true := fun γw γd γf =>
    wp_bootstrapBackendVseSelTM cfg
      iprop((seamWI c d bl i L cfg).sdAt γw γd γf ∗ (member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf)
      ((member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf)
      iprop(False)
      (fun s => iprop(□ ((seamWI c d bl i L cfg).newestR γw s ∨ (seamWI c d bl i L cfg).tornR γw)))
      (w06Tk c d bl i L γf)
      (fun b => iprop(⌜b = true⌝))
      (w06_vse c d bl i (pinInputs a) L cfg hc γw γd γf)
  exact dataR.bootstrapBackend_holdsB_Rt (member c d bl i (pinInputs a)) (seamWI c d bl i L cfg)
    (memberDataNU c d bl i) (image c d bl) sameImage (codeLbStar c d i (pinInputs a)) c.γ { c.γ with reg := r }
    c.γ.boot.length L cfg true hdd hwne rfl (fun _ _ _ => rfl)
    (fun γf j => by
      iunfold codeLbStar
      iintro (H | H)
      · ileft; iExactEq H; rfl
      · iright; iunfold ImgR.NRB; iExactEq H; rfl)
    hWlbMono rfl hMem hWlbPost hFloorNz
    (fun _ _ _ h1 h2 => h1.trans h2) hso hT hR
    storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave
    backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange
    schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
    hSpecVseTM (fresh_exist_half L) hOpenCertRt

/-- I-B, I-L, I-W, I-S, I-CU. **End-to-end linked saved-CI restart `bootstrapBackend` → `bootstrapWALFromSnapshot`
(`walFromSnapR_wpQS`)**: runs the actual Go `bootstrapBackend(cfg, true)` and `bootstrapWALFromSnapshot(cfg, bkl)`,
consuming `walR.rows.law`'s `srvRtCert γ.cl (metaIdx Dn) σ.hs.Term'` and `bootSeal gBoot (metaIdx Dn)` at the real
`be.ci.SetRaftTerm(bwal.st.GetTerm())` via `wp_boot_setRaftTerm`, returning `bootBackendRowsRAtXQS` (preserving
the same `gBoot`, `bootSeal gBoot (metaIdx Dn)`, `ciSaved gBoot γ.cl γA`, and `rtMeta γ.cl tag`). -/
theorem restart_walFromSnap_Rt (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (r : GName)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hbl : 0 < c.γ.cl.bootLen)
    (hc : (member c d bl i (pinInputs a)).cfgOk cfg)
    (hso : storage.snapOpensOk)
    (hOpenCertRt : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ⊢ openCertBRRt (memberDataNU c d bl i) L)
    (ρo : ReqNames) (N : Nat) (γw γd γf lw γl : GName) (Ir : backend.BNames → IProp etcdDistGF)
    (hPin : RestartTmp.kvPin { c.γ with reg := r } ρo.rd.kv)
    (Hcok : bootCfgOk cfg) (Hfnc : cfg.ForceNewCluster' = false) (Hns : cfg.UnsafeNoFsync' = false)
    (HN : N + 7 + bootWB ≤ backend.wbInit) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let R := member c d bl i (pinInputs a)
    let W := seamWI c d bl i L cfg
    let C := memberDataNU c d bl i
    let γ := { c.γ with reg := r }
    let Lk : TLink etcdDistGF := writerLink (srvLink (GF := etcdDistGF) γ lw) (readNamesAt γ ρo) c.γ.boot.length γl
    let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
      dataStoreB C (image c d bl) sameImage L g γd γf (codeLbStar c d i (pinInputs a) L γf) ∗ □ bootClosed g.γb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
      (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ snapHB C L g ss)
    {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := etcdDistGF)⌝ ∗ srvTermPos γ.cl ∗
        □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗ □ kvInv ⟨γ, [], W64 0⟩ ρo.rd.kv ∗
        £ 8 ∗ S γd γf ∗ R.CodeW (atCtx L) γw γf ∗ □ W.sdAt γw γd γf ∗
        memberReceipt R (atCtx L) γw γd ∗ Lk.B ∗ □ (∀ γB : backend.BNames, Ir γB) }}
      (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        ⌜err ≠ GoInterface.nil⌝ ∨
        (⌜err = GoInterface.nil⌝ ∗
          ∃ (gBoot : GName) (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (dB : mvcc.KBReal)
            (Dn : backend.Data) (i0 : Fs.Ino) (tag : Option Nat) (A : List EntryModel) (u : Bool)
            (Hk : backend.Data → IProp etcdDistGF),
            ⌜bk.beExist' = true ∧ bootBackendDataR γA Dn ∧ γA.m0.1 = metaIdx Dn ∧
              uint.nat (metaIdx Dn) = A.length ∧ imageRestAtOn ρo.rd.kv γ.boot (metaIdx Dn) A A Dn⌝ ∗
            backend.wbTok dB.γB ∗
            ⌜srvHkRowPropI dB.P (readNamesAt γ ρo) c.γ.boot.length γA.m0.1 Hk⌝ ∗
            memberSelectedQd c d bl i a L γA γd γf dB.γB i0 Dn ∗
            (WP (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bkl))
            {{ rv, ∃ (bw : Loc) (v : bootstrappedWAL) (h : WalH etcdDistGF) (σ : StorContents) (Hs : WalHist) (cid : w64),
                  ⌜rv = PairV #bw #(GoInterface.nil) ∧ v.lg' = cfg.Logger' ∧ v.haveWAL' = true ∧
                    walReadFacts σ ∧ (σ.b = 0 → σ.base.term' = W64 0) ∧ σ.b ≤ uint.nat (metaIdx Dn) ∧
                    uint.nat (metaIdx Dn) ≤ σ.commit ∧ (uint.nat (metaIdx Dn) = 0 ∨ σ.hs.Term' ≠ W64 0) ∧
                    γ.cl.bootLen ≤ σ.commit⌝ ∗
                  bw ↦ v ∗ bkl ↦ bk ∗
                  bootBackendRowsRAtXQS cfg bk gBoot (rtMeta γ.cl tag) γA (1 : Qp).half.half cil dB γ.cl σ.hs.Term'
                    (∃ J : Fs.Ino, backend.bPathQ dB.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)
                    (Lk := Lk) (rd := true) ∗
                  bootBackendNewInQTM (rtMeta γ.cl tag) N γA dB Dn (some i0) (Ir := Ir)
                    (Pr := srvPrI (readNamesAt γ ρo) c.γ.boot.length γA.ph.ls) (Hk := Hk) ∗
                  wal.restartOkL cfg (memberIdD d i) cid v.w' h σ Hs ∗ (∃ qp, walAreaHeld h.toWalA qp) ∗
                  walRecRows (memberIdD d i) cid σ v ∗
                  W.WOh γw v.w' h σ Hs (metaIdx Dn) ∗ srvRtCert γ.cl (metaIdx Dn) σ.hs.Term' }})) }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI : MemStorReg etcdDistGF := ⟨r⟩
  let R := member c d bl i (pinInputs a)
  let W := seamWI c d bl i L cfg
  let γ := { c.γ with reg := r }
  let Cw := catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)
  let WOc := catchUpRecord Cw
  let CU := fun (w : WalAbs) (j : w64) => catchUpCommitGe w (uint.nat j) ∧ γ.cl.bootLen ≤ (walLastRead w).commit
  have hBoot := restart_backend_Rt c d bl i a L cfg r ht hb hc hso hOpenCertRt ρo N γw γd γf lw γl Ir HN
  have hCU := walCatchUpCUG_linked R W Cw WOc cfg γ (restart_catch_laws c d bl i L cfg (pinInputs a))
  have hOpen := restart_wal_open c d bl i (pinInputs a) L cfg hc
  have hToC := restart_toC c d bl i L cfg (pinInputs a) rfl
  have hRows := restart_rows c d bl i L cfg hbl
  iintro %Φ ⟨#Hpkg, #Hz, Hfg, #Hvoff, #Htp, #Hsrl, #Hkv, Hlc, HS, Hcw, #Hsd, Hrcpt, HLB, #HIr⟩ HΦ
  wp_apply hBoot $$ [Hfg Hlc HS Hcw Hrcpt HLB] as %bkl %err Hr
  · iframe Hfg Hlc HS Hcw Hrcpt HLB; iframe #
    ipureintro; exact ⟨⟨Hcok, Hns, trivial⟩, hPin⟩
  icases Hr with (%herr | ⟨%herr, Hcw, %gBoot, %bk, %γA, %cil, %dB, %Dn, %i0, %tag, %so, %A, %u, %Hk,
    Hbkl, %hbinfo, Hsnap, %hshape, #HcertW, %hsoLe, Hwb, HrowsB, HnewB, %hHkProp, #Hrt0, #Hdb, #Hprov, #HSD,
    %hImg, #HLb, Hmv, #Hpair, #Hconf, HQd⟩)
  · iapply HΦ; ileft; ipureintro; exact herr
  iapply HΦ
  iright
  isplitr; · ipureintro; exact herr
  iexists gBoot, bk, γA, cil, dB, Dn, i0, tag, A, u, Hk
  isplitr
  · ipureintro; exact ⟨hbinfo.1, hbinfo.2.1, hbinfo.2.2, hImg.1, hImg.2.1⟩
  isplitl [Hwb]; · iexact Hwb
  isplitr; · ipureintro; exact hHkProp
  isplitl [HQd]; · iExactEq HQd; rfl
  have hC : walkR.callees (GF := etcdDistGF) (hG := hG) := walkR.callees_linked
  have hdec : membership.membersDecode (backend.rbData dB.P Dn) := walkR.on_membersDecode dB hImg.2.1
  ihave Hcw : R.CodeW hG.goose_localGS γw γf $$ [Hcw]
  · iExactEq Hcw; rfl
  wp_apply (walFromSnapR_wpQS R W WOc catchUpRelR CU cfg (memberIdD d i) γ
      hOpen hToC hCU hRows hC.hBCSSlot hC.hInfo hC.hIDStrP hC.hStr hC.hUint64 hC.hGCh hC.hGTh hC.hSRT
      Hfnc Hns N bkl bk so γw γd γf tag gBoot (rtMeta γ.cl tag) γA (1 : Qp).half.half cil dB Dn i0
      (∃ J : Fs.Ino, backend.bPathQ dB.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)
      (writerLink (srvLink (GF := etcdDistGF) γ lw) (readNamesAt γ ρo) c.γ.boot.length γl)
      Ir (fun _ _ => iprop(True)) hbinfo.2.1 hbinfo.2.2 hdec hshape hsoLe
      (srvPrI (readNamesAt γ ρo) c.γ.boot.length γA.ph.ls) Hk)
    $$ [Hbkl Hsnap Hcw HrowsB HnewB]
    as %bw ⟨%v, %h, %σ, %Hs, %cid, Hbw, %hv, Hbkl, HrowsAt, HnewAt, HrOk, Harea, HRR, %Hσ, HWOh, #HrtC⟩
  · iframe Hbkl Hsnap Hcw HrowsB HnewB; iframe #
    isplitr; · iintro !>; iExactEq HcertW; rfl
    isplitr; · iintro !>; iExactEq Hprov; rfl
    iintro !>; iExactEq HSD; rfl
  iexists bw, v, h, σ, Hs, cid
  iframe Hbw Hbkl HrowsAt HnewAt HrOk Harea HRR HWOh HrtC
  ipureintro
  exact ⟨rfl, hv.1, hv.2, Hσ.1, Hσ.2.1, Hσ.2.2.1, Hσ.2.2.2.1, Hσ.2.2.2.2.1, Hσ.2.2.2.2.2⟩

end X04
end memberRt

section replayRt
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go.BasicIntoValInj] [HasExt idIssueExt]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

namespace X04

/-- I-L, I-B, I-W. **Same `gBoot` + `bootSeal` through replay (`rnMirrorA0_seed` → `wp_ready_set` →
`wp_ci_get_unloaded_savedOpt`) AND first unchanged-index `UnsafeSave` (`ci_hook_runRt`)**:
consumes the exact `bootBackendRowsRAtXQS` (`gBoot`, `bootSeal gBoot (metaIdx Dn)`, `isCI cil γA.ci (ciSaved gBoot γ.cl γA)`,
`ciRaftTerm γA.ci γn.t0`, `rtMeta γ.cl tag`, `srvPrI`, untouched `ciLoadSup`) produced by `restart_walFromSnap_Rt`. -/
theorem restart_replay_and_first_save_Rt
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (γ : SrvRaft) (γr : ReadNames) (k0 : Nat) (lw γl : GName)
    (gBoot : GName) (tag : Option Nat) (bk : bootstrappedBackend) (γA : ApplyNames)
    (cil b t : Loc) (dB : mvcc.KBReal) (Dn : backend.Data) (rt1 : w64) (Hp : IProp GF)
    (Ir : BNames → IProp GF)
    (γn : RNNames GF) (A : List EntryModel) (stB : BSess) (n : Nat)
    (hγnCl : γn.node.cl = γ.cl) (hγrCl : γr.raft.raft.cl = γ.cl)
    (hm0 : γA.m0.1 = metaIdx Dn) (hA0 : uint.Z (metaIdx Dn) ≤ (γn.a0.length : Int))
    (hpos : 0 < max A.length γn.a0.length → γn.t0 ≠ W64 0)
    (hbt : dB.be = b) :
    let Lk : TLink GF := writerLink (srvLink (GF := GF) γ lw) γr k0 γl
    let Pk := batchLockInv γA (rtMeta γ.cl tag γA.ph dB.γB dB.P (Ir dB.γB) (fun _ => iprop(True)))
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
        bootBackendRowsRAtXQS cfg bk gBoot (rtMeta γ.cl tag) γA (1 : Qp).half.half cil dB γ.cl γn.t0 Hp
          (Lk := Lk) (rd := true) ∗
        metaSlot dB.γB dB.P dB.be ∗
        rnLoopTok γn A ∗
        (⌜γn.a0.length = 0⌝ ∨ ∃ c : w64, committedAtTerm γn.node.cl srvClusterN γn.t0 c ∗
          ⌜(γn.a0.length : Int) ≤ uint.Z c⌝) ∗
        rnRtOk γn rt1 n ∗
        □ srvTermPos γ.cl ∗ □ srvRaftLogInv γr.raft ∗
        □ applyRegd γA ∗
        □ (∀ (v : GMap GoString BktData) (m : w64), ⌜m ≠ W64 0⌝ -∗
            □ (ilCertI γr k0 (uint.nat γA.ph.m0.1) v m ∨ applyRetired γA) -∗
            isBackend dB.γB dB.P (mvcc.api.mvccW dB.gx) Pk b (srvPrI γr k0 γA.ph.ls)) ∗
        bF go!"batchTx" b ↦□ t ∗
        batchLocked dB.γB dB.P b stB ∗ Pk ∗ srvPrI γr k0 γA.ph.ls (rbData dB.P stB.S) ∗
        ⌜hookPre dB.P stB⌝ }}
      (App (Val (cil @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetRaftTerm")) (Val #rt1);;
       let: "_" := (App (Val (cil @!! go.GoType.PointerType consistentIndex.ty @!! go!"ConsistentIndex")) (Val #())) in
       App (Val (cil @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
         (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
    {{ RET #();
        ∃ (st' : BSess) (k : w64),
          rnLoopTok γn A ∗
          applyThreadQ γA (1 : Qp).half.half (stLoaded γA ⟨k, γA.m0.1, W64 0, false⟩) ∗
          ciRaftTerm γA.ci (rtMax γn.t0 rt1) ∗
          batchLocked dB.γB dB.P b st' ∗ Pk ∗ srvPrI γr k0 γA.ph.ls (rbData dB.P st'.S) ∗
          □ (ilCertI γr k0 (uint.nat γA.ph.m0.1) (rbData dB.P st'.S) (bkImage.metaIdxOf st'.S) ∨ applyRetired γA) ∗
          dsRt γ.cl tag st'.S }} := by
  let Lk : TLink GF := writerLink (srvLink (GF := GF) γ lw) γr k0 γl
  let Pk := batchLockInv γA (rtMeta γ.cl tag γA.ph dB.γB dB.P (Ir dB.γB) (fun _ => iprop(True)))
  iintro %Φ ⟨#Hbpkg, #Hschpkg, #Hcipkg, Hrows, Hslot, Hloop, #Hboot, #Hjob, #Htp, #Hsrl, #Hreg, #HbeI, #Htx, Hbl, HPk, HPr, %hpre⟩ HΦ
  iunfold bootBackendRowsRAtXQS at Hrows
  iNamed Hrows
  icases Hthr with ⟨%k, Hat, %hk, #Hsup⟩
  -- 1. Seed `rnMirrorA0` from the restart boot state
  icases rnMirrorA0_seed γn A hpos $$ [Hloop] with ⟨Hloop, #Hmir0⟩
  · iframe Hloop Hboot
  -- 2. Advance raft term on Ready via `wp_ready_set gBoot`, reusing the SAME `bootSeal gBoot (metaIdx Dn)`
  wp_bind (App (Val (cil @!! go.GoType.PointerType consistentIndex.ty @!! go!"SetRaftTerm")) (Val #rt1))
  iapply (wp_wand (Φ := fun v => iprop(⌜v = #()⌝ ∗ ciRaftTerm γA.ci (rtMax γn.t0 rt1)))) $$ [Hrt]
  · iapply (wp_ready_set gBoot consistentIndex.wp_SetRaftTerm γn γA cil γn.t0 rt1 n (metaIdx Dn) hA0)
      $$ %(fun v => iprop(⌜v = #()⌝ ∗ ciRaftTerm γA.ci (rtMax γn.t0 rt1))) [Hrt] []
    · iframe Hcipkg Hrt Hjob
      isplitr
      · rw [hγnCl]; iexact HisCI
      · rw [← hm0]; iexact Hseal
    · inext; iintro Hrt; dsimp only
      isplitr
      · ipureintro; rfl
      · iexact Hrt
  iintro %v ⟨%hv, Hrt⟩; subst hv
  wp_pures
  icases rnMirrorA0_next γn γn.t0 rt1 A.length n $$ [] with ⟨#Hmir1, -⟩
  · iframe Hmir0 Hjob
  -- 3. Load unloaded consistent index at quarter share (`some (1/4)`) using untouched `ciLoadSup` and `rnMirrorA0`
  ihave HbeApp : applyBackend γA cil bk.be' $$ [Hown HmetaB Hslot]
  · iunfold applyBackend; iframe Hown; iapply HmetaB $$ Hslot
  wp_apply (wp_ci_get_unloaded_savedOpt gBoot consistentIndex.wp_ConsistentIndex γn γA (some (1 : Qp).half.half)
      cil bk.be' (rtMax γn.t0 rt1) ⟨k, γA.m0.1, W64 0, false⟩ n rfl
      (fun _ _ => by rw [hm0]; exact hA0) Lk (lkMoveK_writer γA γ lw γr k0 γl))
    $$ [Hat HbeApp Hrt] as ⟨Hat, -, Hrt⟩
  · iframe Hcons HbeApp Hrt Hmir1
    isplitr
    · rw [hγnCl]; iexact HisCI
    isplitl [Hat]
    · iunfold applyThreadOpt; iexact Hat
    · rw [hγnCl]; iexact Hsup
  wp_pures
  -- 4. First unchanged-index `UnsafeSave` at `ciSaved gBoot` + `rtMeta γ.cl tag` + `srvPrI`
  have hP : ciKeys dB.P := Hbe.2.2.1
  ihave #HlkW : lkCertW γA Lk (srvPrI γr k0 γA.ph.ls) (ilCertI γr k0 (uint.nat γA.ph.m0.1)) $$ []
  · iapply lkCertW_writerI γA (srvLink γ lw) γr k0 γl $$ Hsrl
  ihave #Hhook := ci_hook_runRt (gBoot := gBoot) (Rw := TRow.triv) (cl := γ.cl) (r := tag)
    consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange
    schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
    γA cil dB.γB dB.P (mvcc.api.mvccW dB.gx) Pk b t hP stB Lk (Ir dB.γB) (fun _ => iprop(True)) metaTMR_Q_true
    (srvPrI γr k0 γA.ph.ls) (ilCertI γr k0 (uint.nat γA.ph.m0.1))
    (fun S => iprop(dsRt γ.cl tag S ∗
      □ (ilCertI γr k0 (uint.nat γA.ph.m0.1) (rbData dB.P S) (bkImage.metaIdxOf S) ∨ applyRetired γA)))
    (fun S m hm _ => by
      have he : bkImage.metaIdxOf S = m.1 := by rw [← metaIdx_of_metaIs hm]; rfl
      iintro ⟨#Hds, #Hc⟩ !>
      rw [he]; iframe Hds Hc)
    (srvPrI γr k0 γA.ph.ls)
    $$ []
  · iframe Hbpkg Hschpkg Hcipkg HbeI Htx HisCI Htp Hcons Hreg HlkW
  wp_apply Hhook $$ [Hbl HPk HPr] as ⟨%st', %ui, %ut, %ur, Hbl, HPk, HPr, ⟨#Hds, #Hc⟩, -⟩
  · iframe Hbl HPk HPr; ipureintro; exact hpre
  iapply HΦ
  iexists st', k
  iframe Hloop Hrt Hbl HPk HPr Hds Hc
  iunfold applyThreadOpt at Hat
  iexact Hat

/-- I-B, I-L, I-S, I-W. Lift `dataR.bootstrapBackend.specRtQ` into `dataR.bootstrapBackend.specPrQTM`
(for `RestartHypsPrQTM` / `bootstrap.wp_restartWalkQS`) by unpacking `LkP : ∃ lw γl, Lk = writerLink (srvLink γ lw) ...`. -/
theorem dataR.bootstrapBackend.specRtQ_to_specPrQTM
    (R : ImgR GF) (W : RestartWI GF) (DM : RestartDM GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (k0 : Nat)
    (S : GName → GName → IProp GF) (rd : Bool) (q : Qp)
    (Qd : ApplyNames → GName → GName → BNames → Fs.Ino → backend.Data → IProp GF)
    (hns : cfg.UnsafeNoFsync' = false)
    (hRt : dataR.bootstrapBackend.specRtQ R W cfg γ k0 S rd q Qd) :
    dataR.bootstrapBackend.specPrQTM R W DM cfg γ S rd q (rtMeta γ.cl)
      (fun ρo γA => srvPrI { ρo.rd with raft := ⟨γ, [], W64 0⟩ } k0 γA.ph.ls)
      (fun ρo Lk => iprop(⌜∃ lw γl, Lk = writerLink (srvLink γ lw) { ρo.rd with raft := ⟨γ, [], W64 0⟩ } k0 γl⌝))
      (fun ρo γA P Hk => srvHkRowPropI P { ρo.rd with raft := ⟨γ, [], W64 0⟩ } k0 γA.m0.1 Hk) Qd := by
  intro ρo N γw γd γf Lk Ir HN
  haveI : Persistent (W.sdAt γw γd γf) := W.sdAt_persistent γw γd γf
  iintro %Φ ⟨#Hpkg, #Hz, %Hcok, Hfg, #Hvoff, #Htp, %Hpin, #Hsrl, #Hkv, Hlc, HS, Hcw, #Hsd, Hrcpt, HLB, #HLkP, #HIr⟩ HΦ
  icases HLkP with %hLk
  obtain ⟨lw, γl, rfl⟩ := hLk
  iapply (hRt ρo N γw γd γf lw γl Ir HN) $$ [Hfg Hlc HS Hcw Hrcpt HLB] [HΦ]
  · iframe Hpkg Hz Hfg Hvoff Htp Hsrl Hkv Hlc HS Hcw Hsd Hrcpt HLB HIr
    isplitr; · ipureintro; exact ⟨Hcok, hns, trivial⟩
    ipureintro; exact Hpin
  inext
  iintro %bkl %err Hres
  iapply HΦ
  icases Hres with (Herr | ⟨%heq, Hcw, %gBoot, %bk, %γA, %cil, %d, %Dn, %i0, %r, %so, %A, %u, %Hk,
    Hbkl, %hbinfo, Hsnap, %hshape, #HnewW, %hsoLe, Hwb, Hrows, Hnew, %hHk, #Hrt0, #Hdb, #Hprov, #HSD,
    %hImg, #HLb, Hmv, #Hpair, Hconf, HQd⟩)
  · ileft; iexact Herr
  · iright
    isplitr; · ipureintro; exact heq
    iframe Hcw
    iexists gBoot, bk, γA, cil, d, Dn, i0, r, so, A, u, Hk
    iframe Hbkl Hsnap HnewW Hwb Hrows Hnew Hdb Hprov HSD Hrt0 HLb Hmv Hpair Hconf HQd
    ipureintro
    exact ⟨hbinfo, hshape, hsoLe, hHk, hImg⟩

end X04
end replayRt

end Skel
end etcd_dist
end EtcdGrove
end Perennial

/- Lean-first (no Rocq counterpart).

**Real restart caller integration — guarded `bootstrapBackend(cfg, true)` with ZERO `openCertBRRt` /
`openCertBRSel` assumptions** (I-B, I-L, I-S, I-W, I-F, I-CU; #92 7710059646, 7711945883, 7712591188,
leaving `RestartRtLinked.lean`, `RestartBackendSelLinked.lean`, `storage/`, `Spec/`, and all fresh files
completely untouched):
* **Part 1:** `lkCertHeld_crLinkI` (over `crLink`, `srvPrI`, `ilCertI`, `batchWrites`, `savedWrites`),
  local guarded `backend.batchTxBuffered.UnsafePut.wp_proofG` / `batchTxBuffered_wp_UnsafeRangeG` (swapping
  `isBackend_bt` -> `isBackendG_bt`, zero edits to `storage/` or `Spec/`), guarded `hookTM_*G`,
  `ci_hook_runRtHeldG`, and `hooks_rtHeldG_direct` taking `▷ isBackendSG (restartPreGate P D γpre)`
  directly for all `m` (including `m = m0 > 0` during Interval 1A!).
* **Part 2:** Linked GH constructors (`backend.wp_newBackendInGH`, `backend.wp_NewInGH`,
  `storage.wp_newBackendInGH`, `storage.wp_OpenBackendInGH`, `storage.wp_OpenSnapshotBackendInGH`,
  `storage.wp_RecoverSnapshotBackendPrInGH`) and `wp_bootstrapBackendVseSelTMGH`.
* **Part 3:** Real `restartGate_bootOpenLawRPTMGH` & `restartGate_bootOpenLawRFPTMGH` discharging
  `hooksOkGH`, `kbIcMRH` (Option B `cmtLastLawRLC` via `restartGate_commitLaw_rt_lc`), `restartPreGate_init`,
  and `srvPrI_recv` with **ZERO `openCertBRRt` / `openCertBRSel` assumptions**.
* **Part 4:** `dataR.bootstrapBackend.specRtWired`, `dataR.bootstrapBackend_holdsB_RtWired`, and
  member-level `X04.restart_backend_RtWired` wiring `restartPendingGuard` split/reassembly at
  `SwapAu0`/`SwapAu1`, shared `R := γpre0=true ∗ γpre1=true`, `restartOpenGateInv_beginClose` +
  `restartOpenGateInv_retire` (reclaiming `lw1 (1/8)` on recovery), `crLink`, `rtClaimRow` (`TM`) vs
  `heldClaimRow` (`TMh`), `lastWriteHalf`, `selectedRestartActive`, `bootBackendRowsRXQSG R`
  (with `monoNatLbOwn gBoot 0`), and `bootBackendNewInMSelTMGH`, with **ZERO `openCertBRRt` /
  `openCertBRSel` assumptions**.

Linking tier (`*Linked`). -/
module

public import Spec.errors.ErrOf
public import Proof.ReceiptTactics
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.SnapshotFirstLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootstrapBackendVseSelGH
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshBackendSelLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartRtLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartCommitWireLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClaimRows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartTicketDefsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartCaller.Results
public import Proof.go_etcd_io.etcd.server.v3.storage.newBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.RecoverSnapshotBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.NewBackendHooks

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

/-! ### Part 1: `lkCertHeld_crLinkI`, local guarded `UnsafePutG`/`UnsafeRangeG`, and `hooks_rtHeldG_direct` -/

namespace etcd_dist
namespace Skel

section bboltGlueG
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [bbolt_sem : go_etcd_io.bbolt.Assumptions]
variable [zap_sem : go_uber_org.zap.Assumptions]

open go_etcd_io.bbolt Fs in
private theorem bbolt_kvGlue_Tx_Bucket_kvwG
    (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Tx.Bucket.spec (GF := GF) (hG := hG)) :
    ∀ (tx : Loc) (γ : DBNames) (D S : backend.Data) (G : GoString → Nat) (name : GoSlice) (n : GoString)
      (dq : DFrac),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ ownWTxG tx γ D S G ∗ name ↦*{dq} n }}
      (App (Val (tx @!! go.GoType.PointerType go_etcd_io.bbolt.Tx.ty @!! go!"Bucket")) (Val #name))
    {{ (b : Loc), RET #b; ownWTxG tx γ D S G ∗ name ↦*{dq} n ∗
        ((⌜S.lookup n = none ∧ b = Loc.null⌝) ∨
         (⌜S.lookup n ≠ none ∧ b ≠ Loc.null⌝ ∗ wBkt tx γ b n (G n))) }} := by
  intro tx γ D S G name n dq
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.ownWTxG, backend.txLive, backend.wBkt, onFs_none hfs]
    iintro %Φ ⟨-, ⟨H, -⟩⟩ HΦ
    iexfalso; iexact H
  · simp only [backend.ownWTxG, backend.txLive, backend.wBkt, onFs_some hfs]
    iintro %Φ ⟨-, Hl, Hn⟩ HΦ
    have h' := h tx γ 1 (wView D S G) name n dq false
    simp only [Bool.false_eq_true, ↓reduceIte] at h'
    try simp only [wView.proj_rw, wView.proj_base, wView.proj_cur, wView.proj_gen, TxView.ro.proj_rw, TxView.ro.proj_base, TxView.ro.proj_cur, TxView.ro.proj_gen, wView_setBkt, wView_dropBkt] at h'
    wp_apply h' $$ [$Hl $Hn] as %b ⟨Hl, Hn, Hr⟩
    · ipureintro; exact fun _ => True.intro
    iapply HΦ; iframe Hl Hn; iexact Hr

open go_etcd_io.bbolt Fs in
private theorem bbolt_kvGlue_Bucket_Put_kvG
    (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Bucket.Put.spec (GF := GF) (hG := hG)) :
    ∀ (tx : Loc) (γ : DBNames) (D S : backend.Data) (G : GoString → Nat) (b : Loc) (n : GoString) (g : Nat)
      (m : backend.BktData) (key value : GoSlice) (kb vb : GoString) (dk : DFrac),
    G n = g → S.lookup n = some m → 0 < kb.length → kb.length ≤ backend.maxKeySize →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ ownWTxG tx γ D S G ∗ wBkt tx γ b n g ∗ key ↦*{dk} kb ∗ value ↦*□ vb }}
      (App (App (Val (b @!! go.GoType.PointerType go_etcd_io.bbolt.Bucket.ty @!! go!"Put")) (Val #key)) (Val #value))
    {{ (err : GoInterface), RET #err; key ↦*{dk} kb ∗
        ((⌜kb.length + vb.length ≤ bbolt.bboltEntryMax ∧ err = GoInterface.nil⌝ ∗
            ownWTxG tx γ D (S.insert n (m.insert kb vb)) G) ∨
         (⌜bbolt.bboltEntryMax < kb.length + vb.length ∧ err ≠ GoInterface.nil⌝ ∗ ownWTxG tx γ D S G)) }} := by
  intro tx γ D S G b n g m key value kb vb dk hg hm hk0 hk1
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.ownWTxG, backend.txLive, backend.wBkt, onFs_none hfs]
    iintro %Φ ⟨-, H, -⟩ HΦ
    iexfalso; iexact H
  · simp only [backend.ownWTxG, backend.txLive, backend.wBkt, onFs_some hfs]
    iintro %Φ ⟨-, Hl, #Hb, Hk, #Hv⟩ HΦ
    subst hg
    have h' := h tx γ (wView D S G) b n m key value kb vb dk DFrac.discard
    try simp only [wView.proj_rw, wView.proj_base, wView.proj_cur, wView.proj_gen, wView_setBkt] at h'
    wp_apply h' $$ [$Hl $Hb $Hk $Hv] as %err ⟨Hk, Hres⟩
    · ipureintro; exact ⟨trivial, hm⟩
    by_cases hbig : bbolt.bboltEntryMax < kb.length + vb.length
    · rw [ite_eq_left (Or.inr (Or.inr hbig))]
      icases Hres with ⟨%He, -, Hl⟩
      iapply HΦ; iframe Hk; iright; iframe Hl; ipureintro; exact ⟨hbig, He⟩
    have hne : ¬ (kb.length = 0 ∨ bbolt.maxKeySize < kb.length ∨ bbolt.bboltEntryMax < kb.length + vb.length) := by
      unfold backend.maxKeySize at hk1; unfold bbolt.maxKeySize; omega
    rw [ite_eq_right hne]
    icases Hres with ⟨%He, -, Hl⟩
    iapply HΦ; iframe Hk; ileft; iframe Hl; ipureintro; exact ⟨by omega, He⟩

open go_etcd_io.bbolt Fs in
private theorem bbolt_kvGlue_Bucket_Cursor_kvwG
    (h : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Bucket.Cursor.spec (GF := GF) (hG := hG)) :
    ∀ (tx : Loc) (γ : DBNames) (D S : backend.Data) (G : GoString → Nat) (b : Loc) (n : GoString) (g : Nat)
      (m : backend.BktData),
    G n = g → S.lookup n = some m →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ ownWTxG tx γ D S G ∗ wBkt tx γ b n g }}
      (App (Val (b @!! go.GoType.PointerType go_etcd_io.bbolt.Bucket.ty @!! go!"Cursor")) (Val #()))
    {{ (c : Loc), RET #c; ownCur tx γ c (wView D S G) (backend.bktEnts m) none ∗ ownWTxG tx γ D S G }} := by
  intro tx γ D S G b n g m hg hm
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.ownWTxG, backend.txLive, backend.wBkt, backend.ownCur, onFs_none hfs]
    iintro %Φ ⟨-, ⟨H, -⟩⟩ HΦ
    iexfalso; iexact H
  · simp only [backend.ownWTxG, backend.txLive, backend.wBkt, backend.ownCur, backend.bktEnts_eq, onFs_some hfs]
    iintro %Φ ⟨-, Hl, #Hb⟩ HΦ
    subst hg
    have h' := h tx γ 1 (wView D S G) b n m
    try simp only [wView.proj_rw, wView.proj_base, wView.proj_cur, wView.proj_gen, TxView.ro.proj_rw, TxView.ro.proj_base, TxView.ro.proj_cur, TxView.ro.proj_gen, wView_setBkt, wView_dropBkt] at h'
    wp_apply h' $$ [$Hl] as %c ⟨Hl, Hc⟩
    · isplitr
      · iExactEq Hb; rfl
      · ipureintro; exact hm
    iapply HΦ; iframe

end bboltGlueG

section guardedHooksDirect
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [HasExt reflectExt] [HasExt idIssueExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [bbolt_sem : go_etcd_io.bbolt.Assumptions]
variable [zap_sem : go_uber_org.zap.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. `lkCertHeld_writer` at `crLink`, `srvPrI`, and `ilCertI` (zero edits to `SaveRtCert.lean`). -/
theorem lkCertHeld_crLinkI (γ : ApplyNames) (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName) :
    srvRaftLogInv (GF := GF) γr.raft ⊢
      lkCertHeld γ (crLink γr lw k0 γil) (srvPrI γr k0 γ.ph.ls) (ilCertI γr k0 (uint.nat γ.ph.m0.1))
        (batchWrites lw γ.ph.q γ.ph.m0.1) (savedWrites lw γ.ph.q γ.ph.m0.1) := by
  iintro #Hlog
  ihave #HW := lkCertW_writerI γ (writeLink (revisionLink γr lw)) γr k0 γil $$ Hlog
  iunfold lkCertW at HW
  unfold crLink lkCertHeld batchWrites savedWrites
  iintro !> %v ⟨HPr, %e, Hf, Hguard⟩
  ihave Hc := HW $$ %v HPr
  iunfold commitLkW at Hc
  iunfold commitLkW
  iintro %s %m %hpd %hok %hge HL
  ihave %hle : ⌜uint.Z e ≤ uint.Z m⌝ $$ [HL Hguard Hf]
  · iunfold consLk at HL
    isimp only [writerLink, writeLink, revisionLink] at HL
    icases HL with (⟨⟨HB, -⟩, -⟩ | ⟨-, ⟨-, He⟩, -⟩)
    · icases Hguard with (%h | ⟨%nm, #Hn⟩)
      · ipureintro; exact Int.le_trans h hge
      · iexfalso; iapply srvLink_B_pub γr.raft.raft lw nm $$ [$Hn $HB]
    iunfold lastWriteHalf at Hf He
    icombine Hf He gives %hag
    ipureintro; rw [hag.2]; exact hok.1
  imod Hc $$ %s %m %hpd %hok %hge HL with ⟨HL, HPr, #HC⟩
  imodintro; isplitl [HL]; · iexact HL
  isplitl [HPr]; · iexact HPr
  isplitr; · iexact HC
  iexists e; iframe Hf Hguard
  ipureintro; exact hle

/-- Guarded `batchTx.unsafePut` over `isBackendG G` (swapping `isBackend_bt` -> `isBackendG_bt`). -/
theorem backend.batchTx.unsafePut.wp_proofG [HasExt reflectExt] (Gb : Data → IProp GF)
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (b t : Loc) (st : BSess) (bk : GoInterface) (bi : BucketInfo)
    (key value : GoSlice) (kb vb : GoString) (dk : DFrac) (seq : Bool)
    (Hk0 : 0 < kb.length) (Hk1 : kb.length ≤ backend.maxKeySize) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isBackendG Gb γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗
        btW γ t st ∗ isBucket bk bi ∗ key ↦*{dk} kb ∗ value ↦*□ vb }}
      (App (App (App (App (Val (btOf t @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTx.ty @!! go!"unsafePut"))
        (Val #bk)) (Val #key)) (Val #value)) (Val #seq))
    {{ RET #(); ⌜kb.length + vb.length ≤ bbolt.bboltEntryMax⌝ ∗
        btW γ t (st.put bi kb vb seq) ∗ key ↦*{dk} kb }} := by
  have hBucket := bbolt_kvGlue_Tx_Bucket_kvwG (GF := GF) bbolt.Tx.wp_Bucket
  have hPut := bbolt_kvGlue_Bucket_Put_kvG (GF := GF) bbolt.Bucket.wp_Put
  wp_start as ⟨#Hb, #Ht, Hw, #Hbk, Hkey, #Hval⟩
  icases isBackendG_bt Gb γ P W Pk b t Pr $$ [Hb Ht] with
    ⟨%db, %lg, %h, %Pkh, %Sv, %HkC, #Hbe, #Hlg, #Hlgn, #-, #-, #-, #-, #-, #-, %HP⟩
  · iframe #
  unfold btW
  icases Hw with ⟨Htx, Hpend, ⟨%G, Hwtx, #Hwr⟩⟩
  unfold isBucket
  icases Hbk with ⟨%bo, %Hbo, #-, #HName, #-⟩
  subst Hbo
  wp_auto
  wp_apply HName as %ns #Hns
  wp_apply (hBucket st.tx st.nm st.C st.S G ns bi.name DFrac.discard) $$ [$Hwtx $Hns] as %bkt ⟨Hwtx, -, Hbr⟩
  icases Hbr with (%Hn | ⟨%Hn, #Hwb⟩)
  · obtain ⟨Hn, Hnil⟩ := Hn
    subst Hnil
    wp_auto
    wp_apply backend.zap.wp_Stringer as %f1 -
    wp_apply backend.zap.wp_Stack as %f2 -
    wp_apply wp_slice_literal
    try (isplitr; (ipureintro; rfl))
    try iintro %_ ⟨_, -⟩
    try wp_auto
    wp_apply backend.zap.Logger.wp_Fatal lg $$ [] as %v Hf
    · iexact Hlgn
    iexfalso; iexact Hf
  obtain ⟨Hn, Hnn⟩ := Hn
  obtain ⟨m, Hm⟩ : ∃ m, st.S.lookup bi.name = some m := Option.ne_none_iff_exists'.mp Hn
  wp_if_destruct
  · exact absurd rfl Hnn
  wp_join with [Hwtx bucket]
  · icases ownWTxG_fill st.tx bkt st.nm st.C st.S G bi.name (G bi.name) $$ [$Hwtx $Hwb] with ⟨%f, Hf, Hback⟩
    wp_auto
    ispecialize Hback $$ %_ %(by decide : ¬ bbolt.float64IsNaN (W64 4606281698874543309)) Hf
    wp_join_done
  wp_apply (hPut st.tx st.nm st.C st.S G bkt bi.name (G bi.name) m key value kb vb dk rfl Hm Hk0 Hk1)
    $$ [$Hwtx $Hwb $Hkey $Hval] as %err ⟨Hkey, Hres⟩
  icases Hres with (⟨%Hok, Hwtx⟩ | ⟨%Hbig, -⟩)
  rotate_left
  · obtain ⟨-, Hne⟩ := Hbig
    obtain ⟨eo, rfl⟩ : ∃ eo, err = GoInterface.ok eo := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok eo => exact ⟨eo, rfl⟩
    wp_auto
    wp_apply backend.zap.wp_Stringer as %f1 -
    wp_apply backend.zap.wp_Error as %f2 -
    wp_apply wp_slice_literal
    try (isplitr; (ipureintro; rfl))
    try iintro %_ ⟨_, -⟩
    try wp_auto
    wp_apply backend.zap.Logger.wp_Fatal lg $$ [] as %v Hf
    · iexact Hlgn
    iexfalso; iexact Hf
  obtain ⟨Hfit, rfl⟩ := Hok
  (try wp_auto)
  iapply HΦ
  isplitr; · ipureintro; exact Hfit
  unfold BSess.put bktOf
  rw [Hm]
  iframe
  iexists G
  iframe
  with_unfolding_all iexact Hwr

/-- Guarded `batchTx.UnsafePut` over `isBackendG G`. -/
theorem backend.batchTx.UnsafePut.wp_proofG [HasExt reflectExt] (Gb : Data → IProp GF)
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (b t : Loc) (st : BSess) (bk : GoInterface) (bi : BucketInfo)
    (key value : GoSlice) (kb vb : GoString) (dk : DFrac)
    (Hk0 : 0 < kb.length) (Hk1 : kb.length ≤ backend.maxKeySize) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isBackendG Gb γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗
        btW γ t st ∗ isBucket bk bi ∗ key ↦*{dk} kb ∗ value ↦*□ vb }}
      (App (App (App (Val (btOf t @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTx.ty @!! go!"UnsafePut"))
        (Val #bk)) (Val #key)) (Val #value))
    {{ RET #(); ⌜kb.length + vb.length ≤ bbolt.bboltEntryMax⌝ ∗
        btW γ t (st.put bi kb vb false) ∗ key ↦*{dk} kb }} := by
  wp_start as ⟨#Hb, #Ht, Hw, #Hbk, Hkey, #Hval⟩
  wp_auto
  wp_apply (backend.batchTx.unsafePut.wp_proofG Gb γ P W Pk Pr b t st bk bi key value kb vb dk false Hk0 Hk1)
    $$ [$Hw $Hkey] as ⟨%Hkv, Hw, Hkey⟩
  · iframe #
  iapply HΦ
  iframe
  ipureintro; exact Hkv

/-- Guarded `batchTxBuffered.UnsafePut` over `isBackendG G` (zero edits to `storage/` or `Spec/`). -/
theorem backend.batchTxBuffered.UnsafePut.wp_proofG [HasExt reflectExt] (Gb : Data → IProp GF)
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (b t : Loc) (st : BSess) (bk : GoInterface) (bi : BucketInfo)
    (key value : GoSlice) (kb vb : GoString)
    (Hhas : P.has bi) (Hk0 : 0 < kb.length) (Hk1 : kb.length ≤ backend.maxKeySize)
    (Hp : sint.Z st.pend + 1 < 2 ^ 58)
    (Hsb : P.SB bi.name = true → (∀ kc vc, (bktOf st.C bi.name).lookup kc = some vc → strLt kc kb) ∧
      st.dl.lookup (bi.name, kb) = none ∧ P.KV kb)
    (Hfv : fkKey bi.name kb → P.FV vb)
    (Hhv : P.hvk bi.name kb = true → P.HV kb vb)
    (Hhw : P.hk bi.name kb = true → P.ok bi.name kb = false → st.cnt.hw = true)
    (c k : Bool) (Hkc : k ≤ c) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isBackendG Gb γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗
        batchLocked γ P b st c ∗ isBucket bk bi ∗ key ↦*□ kb ∗ value ↦*□ vb ∗
        hkPut γ P bi.name kb st.S ∗ rbPut γ P bi.name st.S k ∗ fkPut γ bi.name kb }}
      (App (App (App (Val (t @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty @!! go!"UnsafePut"))
        (Val #bk)) (Val #key)) (Val #value))
    {{ RET #(); batchLocked γ P b (st.put bi kb vb false k) c ∗
        hkPut γ P bi.name kb (st.put bi kb vb false k).S ∗
        rbPut γ P bi.name (st.put bi kb vb false k).S k ∗
        fkPut γ bi.name kb }} := by
  wp_start as ⟨#Hb, #Ht, Hl, #Hbk, #Hkey, #Hval, Hhkp, Hrbp, Hfkp⟩
  icases isBackendG_bt Gb γ P W Pk b t Pr $$ [Hb Ht] with
    ⟨%db0, %lg, %h, %Pkh, %Sv, %HkC, #Hbe, #Hlg, #Hlgn, #Hlim, #Hh, #Hhs, #-, #Hm, #Hdb, %HP⟩
  · iframe #
  unfold batchLocked batchLockedAt batchPhys
  icases Hl with ⟨%t', %db, #Ht', Hown, ⟨%hk, Htxf, Hpend, Hdel, HW, Hhkf, Hhk, Hdb', Hwtx, #Htxdb, Hmu⟩,
    Hg, %Hwf⟩
  icombine Ht Ht' gives %Heq
  subst Heq
  wp_auto
  wp_apply +noauto (backend.batchTx.UnsafePut.wp_proofG Gb γ P W Pk Pr b t st bk bi key value kb vb DFrac.discard Hk0 Hk1)
    $$ [Htxf Hpend Hwtx] as ⟨%Hkv, Hw, -⟩
  · iframe #
    unfold btW; iframe
  unfold btW
  icases Hw with ⟨Htxf, Hpend, Hwtx⟩
  ihave %Hbb := batchGhostAt_bound γ P st false HP Hwf c $$ Hg
  have Hlen : (bkOf st.W.bks bi.id).length < bufBound := by have := Hbb bi.id; omega
  icases batchGhostAt_bufRc γ P st false c $$ Hg with ⟨Hg, #Hbr⟩
  iunfold bufRc at Hbr
  icases Hbr with ⟨%m, #Hm, %Hfit, %Hrb⟩
  wp_raise_receipt Hm
  ihave #Hbr' := bufRc_grow (st := st) (st' := st.put bi kb vb false k) m rfl
    (fun i => put_W_le st bi kb vb false i) Hfit Hrb $$ Hm
  ihave Hrbp : rbPutCell false γ P bi.name st.S k $$ [Hrbp]
  · iExactEq Hrbp; rfl
  imod batchGhost_step_put γ P (st := st) (st' := (st.put bi kb vb false k)) rfl rfl rfl
    (pend_succ_nat Hwf Hp) (fun i => put_W_le st bi kb vb false i) bi.name kb
    (hkData_put_other st bi kb vb false) (rbData_put_other st bi kb vb false)
    (fun hk => fkOkG_put false HP Hhas hk (fun h => (Hsb h).2.2) Hhv)
    (fun hk => fkOkG_putFk false HP Hhas (Hfv hk) (fun h => (Hsb h).2.2) Hhv) (fun hk => fkVals_put false hk)
    (fun _ => ⟨bi.id, Hhas⟩) (BSess.put_S_other st bi kb vb false) rfl
    (trkOk_putS HP Hwf Hhas kb vb false) (fun L _ hd => dlsW_step (dlsS_put false (fun h1 _ => (Hsb h1).2.1))
      (dlsOk_put false (fun h1 _ => (Hsb h1).2.1)) rfl rfl hd) (fun m hm => tkSet_ne _ _ hm)
    k c (fun m hm => by cases k <;> simp [BSess.put, cwAdd, hm]) (fun h => by subst h; rfl)
    (fun h _ => by subst h; right; simp [BSess.put, cwAdd]) (fun h => by subst h; revert Hkc; cases c <;> decide)
    $$ Hbr' Hg Hhkp Hrbp Hfkp
    with ⟨Hg, Hhkp, Hrbp, Hfkp⟩
  wp_apply (backend.txWriteBuffer.wp_put (wbOf t) st.W bk bi key value kb vb Hlen) $$ [$HW] as HW
  · iframe #
  iapply HΦ
  iunfold rbPutCell at Hrbp
  simp only [Bool.false_eq_true, ↓reduceIte]
  iframe Hhkp Hrbp Hfkp
  iexists t, db
  iframe Ht' Hown Hg
  isplitl
  · iexists hk
    simp only [BSess.put, BSess.del, BSess.create, BSess.delBucket]
    iframe; iframe #
  · ipureintro
    exact sessWf_put HP Hwf Hhas (by simp) Hp (fun h => (Hsb h).1) Hhw

/-- Guarded `batchTx.UnsafeRange` over `isBackendG G`. -/
theorem backend.batchTx.UnsafeRange.wp_proofG (Gb : Data → IProp GF)
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (b t : Loc) (st : BSess) (bk : GoInterface) (bi : BucketInfo)
    (key endKey : GoSlice) (kb eb : GoString) (dk de : DFrac) (limit : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isBackendG Gb γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗
        btW γ t st ∗ isBucket bk bi ∗ key ↦*{dk} kb ∗ endKey ↦*{de} eb }}
      (App (App (App (App (Val (btOf t @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTx.ty @!! go!"UnsafeRange"))
        (Val #bk)) (Val #key)) (Val #endKey)) (Val #limit))
    {{ (keys vals : GoSlice), RET (PairV #keys #vals);
        btW γ t st ∗ key ↦*{dk} kb ∗ endKey ↦*{de} eb ∗
        kvsOutRd st.nm st.tx keys vals (cursorRange (bktEnts (bktOf st.S bi.name)) kb eb limit) }} := by
  have hBucket := bbolt_kvGlue_Tx_Bucket_kvwG (GF := GF) bbolt.Tx.wp_Bucket
  have hCursor := bbolt_kvGlue_Bucket_Cursor_kvwG (GF := GF) bbolt.Bucket.wp_Cursor
  wp_start as ⟨#Hb, #Ht, Hw, #Hbk, Hkey, HendKey⟩
  icases isBackendG_bt Gb γ P W Pk b t Pr $$ [Hb Ht] with
    ⟨%db, %lg, %h, %Pkh, %Sv, %HkC, #Hbe, #Hlg, #Hlgn, #-, #-, #-, #-, #-, #-, %HP⟩
  · iframe #
  unfold btW
  icases Hw with ⟨Htx, Hpend, ⟨%G, Hwtx, #Hwr⟩⟩
  unfold isBucket
  icases Hbk with ⟨%bo, %Hbo, #-, #HName, #-⟩
  subst Hbo
  wp_auto
  wp_apply HName as %ns #Hns
  wp_apply (hBucket st.tx st.nm st.C st.S G ns bi.name DFrac.discard) $$ [$Hwtx $Hns] as %bkt ⟨Hwtx, -, Hbr⟩
  icases Hbr with (%Hn | ⟨%Hn, #Hwb⟩)
  · obtain ⟨Hn, Hnil⟩ := Hn
    subst Hnil
    wp_auto
    wp_apply backend.zap.wp_Stringer as %f1 -
    wp_apply backend.zap.wp_Stack as %f2 -
    wp_apply wp_slice_literal
    try (isplitr; (ipureintro; rfl))
    try iintro %_ ⟨_, -⟩
    try wp_auto
    wp_apply backend.zap.Logger.wp_Fatal lg $$ [] as %v Hf
    · iexact Hlgn
    iexfalso; iexact Hf
  obtain ⟨Hn, Hnn⟩ := Hn
  obtain ⟨m, Hm⟩ : ∃ m, st.S.lookup bi.name = some m := Option.ne_none_iff_exists'.mp Hn
  wp_if_destruct
  · exact absurd rfl Hnn
  wp_apply (hCursor st.tx st.nm st.C st.S G bkt bi.name (G bi.name) m rfl Hm) $$ [$Hwtx $Hwb]
    as %c ⟨Hcur, Hwtx⟩
  iunfold ownWTxG at Hwtx
  wp_apply (backend.wp_unsafeRange st.tx c st.nm (wView st.C st.S G) (bktEnts m) none 1 key endKey kb eb dk de limit)
    $$ [$Hcur $Hwtx $Hkey $HendKey] as %keys %vals ⟨⟨%pos', -⟩, Hwtx, Hkey, HendKey, Hout⟩
  iapply HΦ
  unfold bktOf
  rw [Hm]
  iframe
  iexists G
  iunfold ownWTxG
  iframe Hwtx Hwr

/-- Guarded `batchTxBuffered.UnsafeRange` over `isBackendG G`. -/
theorem batchTxBuffered_wp_UnsafeRangeG (Gb : Data → IProp GF)
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (b t : Loc) (st : BSess) (bk : GoInterface) (bi : BucketInfo)
    (key endKey : GoSlice) (kb eb : GoString) (dk de : DFrac) (limit : w64)
    (Hend : endKey = slice.nil ∧ eb = []) (c : Bool := false) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isBackendG Gb γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗
        batchLocked γ P b st c ∗ isBucket bk bi ∗ key ↦*{dk} kb ∗ endKey ↦*{de} eb }}
      (App (App (App (App (Val (t @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty @!! go!"UnsafeRange"))
        (Val #bk)) (Val #key)) (Val #endKey)) (Val #limit))
    {{ (keys vals : GoSlice), RET (PairV #keys #vals);
        batchLocked γ P b st c ∗ key ↦*{dk} kb ∗ endKey ↦*{de} eb ∗
        kvsOutRd st.nm st.tx keys vals (cursorRange (bktEnts (bktOf st.S bi.name)) kb eb limit) ∗
        □ (∀ (s : GoSlice) (v : GoString) (st' : BSess), rdB st.nm st.tx s v -∗
          batchLocked γ P b st' c -∗ ⌜st'.tx = st.tx ∧ st'.nm = st.nm⌝ -∗
          ∃ dq : DFrac, s ↦*{dq} v ∗ (s ↦*{dq} v -∗ batchLocked γ P b st' c)) }} := by
  wp_start as ⟨#Hb, #Ht, Hl, #Hbk, Hkey, HendKey⟩
  ihave #Hacc : (□ (∀ (s : GoSlice) (v : GoString) (st' : BSess), rdB st.nm st.tx s v -∗
      batchLocked γ P b st' c -∗ ⌜st'.tx = st.tx ∧ st'.nm = st.nm⌝ -∗
      ∃ dq : DFrac, s ↦*{dq} v ∗ (s ↦*{dq} v -∗ batchLocked γ P b st' c)) : IProp GF) $$ []
  · iintro !> %s %v %st' Hr Hl %Htx
    iapply batchLocked_rdB γ P b st st' s v c $$ [$Hr $Hl]
    ipureintro; exact Htx
  icases isBackendG_bt Gb γ P W Pk b t Pr $$ [Hb Ht] with
    ⟨%db0, %lg, %h, %Pkh, %Sv, %HkC, #Hbe, #Hlg, #Hlgn, #Hlim, #Hh, #Hhs, #-, #Hm, #Hdb, %HP⟩
  · iframe #
  unfold batchLocked batchLockedAt batchPhys
  icases Hl with ⟨%t', %db, #Ht', Hown, ⟨%hk, Htxf, Hpend, Hdel, HW, Hhkf, Hhk, Hdb', Hwtx, #Htxdb, Hmu⟩,
    Hg, %Hwf⟩
  icombine Ht Ht' gives %Heq
  subst Heq
  wp_apply (backend.batchTx.UnsafeRange.wp_proofG Gb γ P W Pk Pr b t st bk bi key endKey kb eb dk de limit)
    $$ [Htxf Hpend Hwtx $Hkey $HendKey] as %keys %vals ⟨Hw, Hkey, HendKey, Hout⟩
  · iframe #
    unfold btW; iframe
  unfold btW
  icases Hw with ⟨Htxf, Hpend, Hwtx⟩
  iapply HΦ
  iframe Hkey HendKey Hout
  isplitl
  · iexists t, db
    iframe; iframe #
    ipureintro; exact Hwf
  iexact Hacc

open _root_.Perennial.go_etcd_io.etcd.server.v3.storage in
private theorem hookTM_put_ciG [HasExt reflectExt] (Gb : Data → IProp GF)
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc) (st0 : BSess) (γi γt γr : GName)
    (r : Option (w64 × w64)) (hP : ciKeys P) (hpre : hookPre P st0)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackendG Gb γ P W Pk b Pb ∗ bF go!"batchTx" b ↦□ t ⊢
      metaPutSpec (btIface t) schema.ciKeyBytes (fun m x => (x, m.2))
        (fun m => hookTM γ P b st0 γi γt γr m r) (token γi) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Ht⟩
  unfold metaPutSpec
  iintro %bk %key %val %m %x %Φ !> ⟨#HM, #Hkey, Hval, HTM, HPT, %Hx⟩ HΦ
  icases isBackendG_b Gb γ P W Pk b Pb $$ Hb with ⟨%t', %rt, %db, %lg, -, -, -, -, -, -, -, -, -, -, -, %HPw⟩
  dsimp only
  unfold hookTM
  icases HTM with ⟨%st, %ui, %ut, %ur, Hl, Hhk, Hti, Htt, Htr, %Hm⟩
  obtain ⟨hm, hrt, hcl, hr, hz⟩ := Hm
  cases ui
  rotate_left
  · simp only [↓reduceIte]
    iexfalso; iapply token_exclusive $$ Hti HPT
  simp only [Bool.false_eq_true, ↓reduceIte]
  ihave #Hbk := mvcc.meta_isBucket schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket bk $$ [$Hsch $HM]
  imod ownSlice_persist $$ Hval with #Hval
  have hpend : sint.Z st.pend + 1 < 2 ^ 58 := by
    have h1 := hr.2.2.2.2.2.1; have h2 := hpre.2.1; have h3 := hP.2.2.1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    revert h1; split <;> split <;> intro h1 <;> omega
  have hSB : P.SB mvcc.metaBI.name = true → (∀ kc vc,
      (bktOf st.C mvcc.metaBI.name).lookup kc = some vc → strLt kc schema.ciKeyBytes) ∧
      st.dl.lookup (mvcc.metaBI.name, schema.ciKeyBytes) = none ∧ P.KV schema.ciKeyBytes := by
    intro h; have := HPw.2.2.2.2 _ h
    rw [show mvcc.metaBI.name = schema.metaName from rfl, hP.2.1] at this; cases this
  have hhk : P.hk mvcc.metaBI.name schema.ciKeyBytes = true := ciKeys_hk hP (Or.inl rfl)
  have hhk' : P.hk schema.metaName schema.ciKeyBytes = true := ciKeys_hk hP (Or.inl rfl)
  have hok' : P.ok schema.metaName schema.ciKeyBytes = false := BParams.ok_of_not_okKey (by decide)
  wp_apply (backend.batchTxBuffered.UnsafePut.wp_proofG Gb γ P W Pk Pb b t st bk mvcc.metaBI key val schema.ciKeyBytes (u64Be x) hP.1
      (by decide) (by decide) hpend hSB (fun h => absurd h (by decide))
      (fun _ => hP.2.2.2.2.2.2.2 _ _ ⟨fun _ => ⟨x, Hx, rfl⟩, fun h => absurd h (by decide)⟩)
      (fun _ _ => by rw [hr.2.2.2.2.2.2.2.2.1.1]; exact hpre.1) false false (by decide))
    $$ [$Hb $Ht $Hl $Hbk $Hkey $Hval Hhk] as ⟨Hl, Hhk, -, -⟩
  · iframe #
    rw [fkPut_eq γ _ _ (by decide)]
    rw [hkPut_hk hhk (BParams.ok_of_not_okKey (by decide))]
    iframe Hhk
    simp only [rbPut, show mvcc.metaBI.name = schema.metaName from rfl, hP.2.2.2.2.2.2.1,
      Bool.false_eq_true, ↓reduceIte]
    repeat (first | itrivial | isplitr)
  iapply HΦ
  simp only [hkPut, hkPutH, hok', hhk', Bool.false_eq_true, ↓reduceIte]
  iexists (st.put mvcc.metaBI schema.ciKeyBytes (u64Be x) false), true, ut, ur
  rw [show (st.put mvcc.metaBI schema.ciKeyBytes (u64Be x) false).S =
    st.S.insert schema.metaName ((bktOf st.S schema.metaName).insert schema.ciKeyBytes (u64Be x))
    from rfl]
  simp only [eq_self_iff_true, ↓reduceIte]
  iframe Hl Hhk HPT Htt Htr
  ipureintro
  refine ⟨metaIs_put_ci hm Hx, by rw [metaRaftTermOf_put_other ci_ne_rt]; exact hrt,
    by rw [dget_put, ite_eq_right (fun h' => absurd h'.2 (by decide))]; exact hcl, ?_, fun h _ _ => False.elim (Hx h)⟩
  have := hookRun_put (vb := u64Be x) HPw hP hr hpend (Or.inl ⟨rfl, rfl⟩)
  simpa [ci_ne_term, ci_ne_rt] using this

open _root_.Perennial.go_etcd_io.etcd.server.v3.storage in
private theorem hookTM_put_termG [HasExt reflectExt] (Gb : Data → IProp GF)
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc) (st0 : BSess) (γi γt γr : GName)
    (r : Option (w64 × w64)) (hP : ciKeys P) (hpre : hookPre P st0)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackendG Gb γ P W Pk b Pb ∗ bF go!"batchTx" b ↦□ t ⊢
      metaPutSpec (btIface t) schema.termKeyBytes (fun m x => (m.1, x))
        (fun m => hookTM γ P b st0 γi γt γr m r) (token γt) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Ht⟩
  unfold metaPutSpec
  iintro %bk %key %val %m %x %Φ !> ⟨#HM, #Hkey, Hval, HTM, HPT, %Hx⟩ HΦ
  icases isBackendG_b Gb γ P W Pk b Pb $$ Hb with ⟨%t', %rt, %db, %lg, -, -, -, -, -, -, -, -, -, -, -, %HPw⟩
  dsimp only
  unfold hookTM
  icases HTM with ⟨%st, %ui, %ut, %ur, Hl, Hhk, Hti, Htt, Htr, %Hm⟩
  obtain ⟨hm, hrt, hcl, hr, hz⟩ := Hm
  cases ut
  rotate_left
  · simp only [↓reduceIte]
    iexfalso; iapply token_exclusive $$ Htt HPT
  simp only [Bool.false_eq_true, ↓reduceIte]
  ihave #Hbk := mvcc.meta_isBucket schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket bk $$ [$Hsch $HM]
  imod ownSlice_persist $$ Hval with #Hval
  have hpend : sint.Z st.pend + 1 < 2 ^ 58 := by
    have h1 := hr.2.2.2.2.2.1; have h2 := hpre.2.1; have h3 := hP.2.2.1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    revert h1; split <;> split <;> intro h1 <;> omega
  have hSB : P.SB mvcc.metaBI.name = true → (∀ kc vc,
      (bktOf st.C mvcc.metaBI.name).lookup kc = some vc → strLt kc schema.termKeyBytes) ∧
      st.dl.lookup (mvcc.metaBI.name, schema.termKeyBytes) = none ∧ P.KV schema.termKeyBytes := by
    intro h; have := HPw.2.2.2.2 _ h
    rw [show mvcc.metaBI.name = schema.metaName from rfl, hP.2.1] at this; cases this
  have hhk : P.hk mvcc.metaBI.name schema.termKeyBytes = true := ciKeys_hk hP (Or.inr rfl)
  have hhk' : P.hk schema.metaName schema.termKeyBytes = true := ciKeys_hk hP (Or.inr rfl)
  have hok' : P.ok schema.metaName schema.termKeyBytes = false := BParams.ok_of_not_okKey (by decide)
  wp_apply (backend.batchTxBuffered.UnsafePut.wp_proofG Gb γ P W Pk Pb b t st bk mvcc.metaBI key val schema.termKeyBytes (u64Be x) hP.1
      (by decide) (by decide) hpend hSB (fun h => absurd h (by decide))
      (fun _ => hP.2.2.2.2.2.2.2 _ _ ⟨fun _ => ⟨x, Hx, rfl⟩, fun h => absurd h (by decide)⟩)
      (fun _ _ => by rw [hr.2.2.2.2.2.2.2.2.1.1]; exact hpre.1) false false (by decide))
    $$ [$Hb $Ht $Hl $Hbk $Hkey $Hval Hhk] as ⟨Hl, Hhk, -, -⟩
  · iframe #
    rw [fkPut_eq γ _ _ (by decide)]
    rw [hkPut_hk hhk (BParams.ok_of_not_okKey (by decide))]
    iframe Hhk
    simp only [rbPut, show mvcc.metaBI.name = schema.metaName from rfl, hP.2.2.2.2.2.2.1,
      Bool.false_eq_true, ↓reduceIte]
    repeat (first | itrivial | isplitr)
  iapply HΦ
  simp only [hkPut, hkPutH, hok', hhk', Bool.false_eq_true, ↓reduceIte]
  iexists (st.put mvcc.metaBI schema.termKeyBytes (u64Be x) false), ui, true, ur
  rw [show (st.put mvcc.metaBI schema.termKeyBytes (u64Be x) false).S =
    st.S.insert schema.metaName ((bktOf st.S schema.metaName).insert schema.termKeyBytes (u64Be x))
    from rfl]
  simp only [eq_self_iff_true, ↓reduceIte]
  iframe Hl Hhk HPT Hti Htr
  ipureintro
  refine ⟨metaIs_put_term hm Hx, by rw [metaRaftTermOf_put_other term_ne_rt]; exact hrt,
    by rw [dget_put, ite_eq_right (fun h' => absurd h'.2 (by decide))]; exact hcl, ?_, fun _ h _ => False.elim (Hx h)⟩
  have := hookRun_put (vb := u64Be x) HPw hP hr hpend (Or.inr (Or.inl ⟨rfl, rfl⟩))
  simpa [ci_ne_term.symm, term_ne_rt] using this

open _root_.Perennial.go_etcd_io.etcd.server.v3.storage in
private theorem hookTM_rangeG (Gb : Data → IProp GF)
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc) (st0 : BSess) (γi γt γr : GName)
    (r : Option (w64 × w64)) (kn : GoString) (sel : MetaCI → w64)
    (hsel : ∀ (S : Data) (m : MetaCI), metaIs S m → dget S schema.metaName kn = encMeta (sel m))
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackendG Gb γ P W Pk b Pb ∗ bF go!"batchTx" b ↦□ t ⊢
      metaRangeSpec (btIface t) kn sel ⊤ (fun m => hookTM γ P b st0 γi γt γr m r)
        (fun m => hookTM γ P b st0 γi γt γr m r) iprop(True) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Ht⟩
  unfold metaRangeSpec
  iintro %bk %key %Φ #HM #Hkey - HAU
  unfold readAU
  imod HAU with ⟨%m, HTM, Hclose⟩
  dsimp only
  unfold hookTM
  icases HTM with ⟨%st, %ui, %ut, %ur, Hl, Hhk, Hti, Htt, Htr, %Hm⟩
  obtain ⟨hm, hrt, hcl, hr, hz⟩ := Hm
  ihave #Hbk := mvcc.meta_isBucket schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket bk $$ [$Hsch $HM]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply wp_fupd
  wp_apply (batchTxBuffered_wp_UnsafeRangeG Gb γ P W Pk Pb b t st bk mvcc.metaBI key slice.nil kn []
      DFrac.discard DFrac.discard (W64 0) ⟨rfl, rfl⟩)
    $$ [$Hb $Ht $Hl $Hbk $Hkey $Hnil] as %ks %vs ⟨Hl, -, -, Hout, #Hcap⟩
  irevert Hout
  rw [cursorRange_single _ _ _ (bktEnts_sorted _), lastVal_bktEnts]
  iintro Hout
  imod mvcc.kvsOutRd_keyVals st.nm st.tx ks vs _ kn $$ Hout with #Hkv
  have hv : (bktOf st.S schema.metaName).lookup kn = encMeta (sel m) := by
    rw [← dget_eq_bktOf]; exact hsel st.S m hm
  ihave #Hkv2 := keyVals_enc hv $$ Hkv
  imod Hclose $$ [Hl Hhk Hti Htt Htr] with HΨ
  · iexists st, ui, ut, ur; iframe; ipureintro; exact ⟨hm, hrt, hcl, hr, hz⟩
  imodintro
  iapply HΨ
  isplitr
  rotate_left
  · itrivial
  unfold metaValsA metaRdVals
  by_cases h0 : sel m = W64 0
  · simp only [h0, ↓reduceIte]; iexact Hkv2
  · simp only [h0, ↓reduceIte]
    icases Hkv2 with ⟨%vsl, #Hvs, #Hrd⟩
    iexists vsl
    iframe Hvs
    iintro !> ⟨HTM, -⟩
    icases HTM with ⟨%st', %ui', %ut', %ur', Hl', Hhk', Hti', Htt', Htr', %Hm'⟩
    have htx : st'.tx = st.tx ∧ st'.nm = st.nm :=
      ⟨by rw [Hm'.2.2.2.1.2.2.2.2.2.2.2.1.1, hr.2.2.2.2.2.2.2.1.1], by rw [Hm'.2.2.2.1.2.2.2.2.2.2.2.1.2, hr.2.2.2.2.2.2.2.1.2]⟩
    ihave Hc := Hcap $$ %vsl %(u64Be (sel m)) %st' Hrd Hl'
    ihave Hc2 := Hc $$ []
    · ipureintro; exact htx
    icases Hc2 with ⟨%dq', Hsl, Hcl⟩
    iexists dq'
    iframe Hsl
    iintro Hsl
    ihave Hl' := Hcl $$ Hsl
    isplitl
    · iexists st', ui', ut', ur'; iframe; ipureintro; exact Hm'
    · itrivial

open _root_.Perennial.go_etcd_io.etcd.server.v3.storage in
private theorem hookTM_writerG [HasExt reflectExt] (Gb : Data → IProp GF)
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc) (st0 : BSess) (γi γt γr : GName)
    (r : Option (w64 × w64)) (hP : ciKeys P) (hpre : hookPre P st0)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackendG Gb γ P W Pk b Pb ∗ bF go!"batchTx" b ↦□ t ⊢
      metaWriter (btIface t) (fun m => hookTM γ P b st0 γi γt γr m r) (token γi) (token γt) := by
  iintro #H
  unfold metaWriter metaReader
  isplitr
  · isplitr
    · iintro !>
      iapply hookTM_rangeG Gb γ P W Pk b t st0 γi γt γr r schema.ciKeyBytes Prod.fst (fun _ _ h => h.1) (Pb := Pb) $$ H
    · iintro !>
      iapply hookTM_rangeG Gb γ P W Pk b t st0 γi γt γr r schema.termKeyBytes Prod.snd (fun _ _ h => h.2) (Pb := Pb) $$ H
  isplitr
  · iintro !>
    iapply hookTM_put_ciG Gb γ P W Pk b t st0 γi γt γr r hP hpre (Pb := Pb) $$ H
  · iintro !>
    iapply hookTM_put_termG Gb γ P W Pk b t st0 γi γt γr r hP hpre (Pb := Pb) $$ H

open _root_.Perennial.go_etcd_io.etcd.server.v3.storage in
private theorem hookTM_rtWriterG [HasExt reflectExt] (Gb : Data → IProp GF)
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc) (st0 : BSess) (γi γt γr : GName)
    (hP : ciKeys P) (hpre : hookPre P st0)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackendG Gb γ P W Pk b Pb ∗ bF go!"batchTx" b ↦□ t ⊢
      metaRtWriter (btIface t) (hookTM γ P b st0 γi γt γr) (token γr) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Ht⟩
  unfold metaRtWriter
  iintro !> %bk %key %val %m %r %k %rt %Φ !> ⟨#HM, #Hkey, Hval, HTM, HPT, %Hx⟩ HΦ
  icases isBackendG_b Gb γ P W Pk b Pb $$ Hb with ⟨%t', %rt', %db, %lg, -, -, -, -, -, -, -, -, -, -, -, %HPw⟩
  unfold hookTM
  icases HTM with ⟨%st, %ui, %ut, %ur, Hl, Hhk, Hti, Htt, Htr, %Hm⟩
  obtain ⟨hm, hrt, hcl, hr, hz⟩ := Hm
  cases ur
  rotate_left
  · simp only [↓reduceIte]; iexfalso; iapply token_exclusive $$ Htr HPT
  simp only [Bool.false_eq_true, ↓reduceIte]
  ihave #Hbk := mvcc.meta_isBucket schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket bk $$ [$Hsch $HM]
  imod ownSlice_persist $$ Hval with #Hval
  have hpend : sint.Z st.pend + 1 < 2 ^ 58 := by
    have h1 := hr.2.2.2.2.2.1; have h2 := hpre.2.1; have h3 := hP.2.2.1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    revert h1; split <;> split <;> intro h1 <;> omega
  have hSB : P.SB mvcc.metaBI.name = true → (∀ kc vc,
      (bktOf st.C mvcc.metaBI.name).lookup kc = some vc → strLt kc schema.raftTermKeyBytes) ∧
      st.dl.lookup (mvcc.metaBI.name, schema.raftTermKeyBytes) = none ∧ P.KV schema.raftTermKeyBytes := by
    intro h; have := HPw.2.2.2.2 _ h
    rw [show mvcc.metaBI.name = schema.metaName from rfl, hP.2.1] at this; cases this
  have hhk : P.hk mvcc.metaBI.name schema.raftTermKeyBytes = true := ciKeys_hk_rt hP
  have hhk' : P.hk schema.metaName schema.raftTermKeyBytes = true := ciKeys_hk_rt hP
  have hok' : P.ok schema.metaName schema.raftTermKeyBytes = false := BParams.ok_of_not_okKey (by decide)
  wp_apply (backend.batchTxBuffered.UnsafePut.wp_proofG Gb γ P W Pk Pb b t st bk mvcc.metaBI key val schema.raftTermKeyBytes
      (u64Be k ++ u64Be rt) hP.1 (by decide) (by decide) hpend hSB (fun h => absurd h (by decide))
      (fun _ => hP.2.2.2.2.2.2.2 _ _ ⟨fun h => h.elim (fun h => (ci_ne_rt h.symm).elim)
        (fun h => (term_ne_rt h.symm).elim), fun h => absurd h (by decide)⟩)
      (fun _ _ => by rw [hr.2.2.2.2.2.2.2.2.1.1]; exact hpre.1) false false (by decide))
    $$ [$Hb $Ht $Hl $Hbk $Hkey $Hval Hhk] as ⟨Hl, Hhk, -, -⟩
  · iframe #
    rw [fkPut_eq γ _ _ (by decide)]
    rw [hkPut_hk hhk (BParams.ok_of_not_okKey (by decide))]
    iframe Hhk
    simp only [rbPut, show mvcc.metaBI.name = schema.metaName from rfl, hP.2.2.2.2.2.2.1,
      Bool.false_eq_true, ↓reduceIte]
    repeat (first | itrivial | isplitr)
  iapply HΦ
  simp only [hkPut, hkPutH, hok', hhk', Bool.false_eq_true, ↓reduceIte]
  iexists (st.put mvcc.metaBI schema.raftTermKeyBytes (u64Be k ++ u64Be rt) false), ui, ut, true
  rw [show (st.put mvcc.metaBI schema.raftTermKeyBytes (u64Be k ++ u64Be rt) false).S =
    st.S.insert schema.metaName ((bktOf st.S schema.metaName).insert schema.raftTermKeyBytes
      (u64Be k ++ u64Be rt)) from rfl]
  simp only [eq_self_iff_true, ↓reduceIte]
  iframe Hl Hhk HPT Hti Htt
  ipureintro
  refine ⟨metaIs_put_rt hm, metaRaftTermOf_put_rt k rt,
    by rw [dget_put, ite_eq_right (fun h' => absurd h'.2 (by decide))]; exact hcl, ?_, fun _ _ h => by cases h⟩
  have := hookRun_put (vb := u64Be k ++ u64Be rt) HPw hP hr hpend (Or.inr (Or.inr ⟨rfl, rfl⟩))
  simpa [ci_ne_rt.symm, term_ne_rt.symm] using this

/-- Guarded `ci_hook_runRtHeld` taking `isBackendG Gb` directly (works for all `m`, including
`m = m0 > 0` during Interval 1A before `R` or `γpre` is released!). -/
theorem ci_hook_runRtHeldG [HasExt reflectExt] (Gb : Data → IProp GF)
    (cl : Cluster) (r : Option Nat)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hCP : ∀ greg gdn k tm rt,
      CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P) (st : BSess) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF) (Hk : Data → IProp GF)
    (hHk : ∀ (S : Data) (m : MetaCI), metaIs S m → uint.Z γA.ph.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl r S ∗ □ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢ □ Hk S)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (I : IProp GF) (J : w64 → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isBackendG Gb γ P W Pk b Pb ∗ bF go!"batchTx" b ↦□ t ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA TRow.triv Lk) ∗
      applyRegd γA ∗ lkCertHeld γA Lk Pr Hc I J ⊢
      {{ batchLocked γ P b st ∗ batchLockInv γA (rtMeta cl r γA.ph γ P Ir Q) ∗ I ∗ Pr (rbData P st.S) ∗
          ⌜hookPre P st⌝ }}
        (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
          (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ (st' : BSess) (ui ut ur : Bool), batchLocked γ P b st' ∗
          batchLockInv γA (fun mm => iprop(rtMeta cl r γA.ph γ P Ir Q mm ∗ heldAt γA I J mm.1)) ∗
          Pr (rbData P st'.S) ∗ □ Hk st'.S ∗
          ⌜hookRun P st st' ui ut ur ∧ storage.saveAtZero st st'⌝ }} := by
  apply texan_of_strong _ _ _ _ _ (by rfl)
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hreg, #Hlc⟩ %Φ ⟨Hl, Hbl, HI, HPr, %Hpre⟩ HΦ
  iunfold batchLockInv at Hbl
  icases Hbl with ⟨%mm, Hmt, HTM, Hpend, #HregF, #Htm⟩
  icases rtMeta_agree cl r γA.ph γ hP b st mm Ir Q $$ [$Hl $HTM]
    with ⟨Hl, Hhk, %Hmm, Hck, #Hrk, #HD, HIr⟩
  imod token_alloc with ⟨%γi, Hti⟩
  imod token_alloc with ⟨%γt, Htt⟩
  imod token_alloc with ⟨%γr, Htr⟩
  ihave HTM : hookTM γ P b st γi γt γr mm (metaRaftTermOf st.S) $$ [Hl Hhk]
  · unfold hookTM
    iexists st, false, false, false
    iframe Hl Hhk
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitr; · itrivial
    isplitr; · itrivial
    isplitr; · itrivial
    ipureintro; exact ⟨Hmm, by trivial, by trivial, hookRun_refl P st, fun _ _ _ => True.intro⟩
  imod regd_mt_ge (Lk := Lk) γA mm.1 $$ Hinv Hreg Hmt with ⟨Hmt, %Hge⟩
  iapply wp_fupd
  iapply (consistentIndex.wp_UnsafeSave ci γA.ci (CIP γA.reg γA.dn) (btIface t) (hookTM γ P b st γi γt γr)
      (token γi) (token γt) (token γr) mm (metaRaftTermOf st.S)) $$
    [HTM Hti Htt Htr] [Hmt Hpend HΦ HIr Hck HPr HI]
  · iframe Hcpkg Hci HTM Hti Htt Htr
  iunfold lkCertHeld at Hlc
  iapply (commit_save_auL (Rw := TRow.triv) γA mm _ Lk
    (fun m => iprop(Pr (rbData P st.S) ∗ (□ Hc (rbData P st.S) m) ∗ J m))
    (iprop(Pr (rbData P st.S) ∗ I))) $$ Hinv Hmt Hpend Hreg [HPr HI] [Hlc]
  · iframe HPr HI
  · iintro HX; iapply Hlc $$ %(rbData P st.S) HX
  iintro %k %s %Hmono %Hok Hmt Hpend - #Hkd HRc
  ihave ⟨HPr, #HHc, Hheld⟩ : iprop(Pr (rbData P st.S) ∗
      (□ (Hc (rbData P st.S) (if k = W64 0 then mm.1 else k) ∨ applyRetired γA)) ∗
      heldAt γA I J (if k = W64 0 then mm.1 else k)) $$ [HRc]
  · icases HRc with (⟨HPr, #HHc, HJ⟩ | ⟨⟨HPr, HI⟩, #HHr⟩)
    · iframe HPr; isplitr [HJ]
      · imodintro; ileft; iexact HHc
      · iunfold heldAt; ileft; iexact HJ
    · iframe HPr; isplitr [HI]
      · imodintro; iright; iexact HHr
      · iunfold heldAt; iright; iframe HI HHr
  isplitr
  · ipureintro; exact Hmono
  isplitr
  · iintro !> %hne
    ihave #Hw := hookTM_writerG Gb γ P W Pk b t st γi γt γr (metaRaftTermOf st.S) hP Hpre (Pb := Pb) $$ [$Hpkg $Hsch $Hb $Ht]
    ihave #Hwr := hookTM_rtWriterG Gb γ P W Pk b t st γi γt γr hP Hpre (Pb := Pb) $$ [$Hpkg $Hsch $Hb $Ht]
    iframe Hw Hwr
  iintro %tm %rtm #HP #HrsP HTM
  ihave %hrs := applyRegdF_rs γA $$ HregF
  ihave #HrsP : rsP (GF := GF) γA.ph.rs rtm $$ [HrsP]
  · rw [hrs]; iexact HrsP
  unfold hookTM
  icases HTM with ⟨%st', %ui, %ut, %ur, Hl, Hhk, -, -, -, %Hm'⟩
  have hrb : rbData P st'.S = rbData P st.S := Hm'.2.2.2.1.2.2.2.1
  ihave HPr : Pr (rbData P st'.S) $$ [HPr]
  · rw [hrb]; iexact HPr
  ihave #HP0 : iprop(⌜k = W64 0⌝ ∨ □ srvCIP cl γA.reg γA.dn k tm rtm) $$ []
  · icases HP with (%hz | #Hp)
    · ileft; ipureintro; exact hz
    · iright; iintro !>
      ihave ⟨#Hsc, -⟩ := hCP γA.reg γA.dn k tm rtm $$ Hp
      iexact Hsc
  imod (hook_pairP (Lk := Lk) cl γA mm k tm rtm Hge Hmono) $$ Hinv Hreg Hmt HP0 with ⟨Hmt, #HP', %Hb⟩
  ihave #Hrt := dsRt_after_save cl γA.ph r st.S st'.S mm k tm rtm Hmm Hm'.1 Hm'.2.1 Hb $$ []
  · iframe HD
    icases HP with (%hz | #Hp)
    · ileft; ipureintro; exact Or.inl hz
    · ihave ⟨-, #Hcert⟩ := hCP γA.reg γA.dn k tm rtm $$ Hp
      icases Hcert with (%hz | #Hc)
      · ileft; ipureintro; exact Or.inr hz
      · iright; iexact Hc
  have hlow : uint.Z γA.ph.m0.1 ≤ uint.Z (metaAfterSave mm k tm).1 := by
    rw [metaAfterSave_fst]; split
    · exact Hge
    · next h => exact Int.le_trans Hge (Hmono h)
  ihave #HHk : iprop(□ Hk st'.S) $$ []
  · iapply (hHk st'.S (metaAfterSave mm k tm) Hm'.1 hlow)
    iframe Hrt
    rw [metaAfterSave_fst, hrb]; iexact HHc
  ihave Hck : metaCk (GF := GF) γA.ph P st'.S $$ [Hck]
  · unfold metaCk; rw [claimOfP_congr Hm'.2.2.1]; iexact Hck
  imod (metaTMR_after_save (Ir := Ir) (Q := Q) (hQ := hQ) cl γA.ph γ P mm k tm rtm st'.S (metaRaftTermOf st.S) Hm'.1
      Hm'.2.1 Hb Hmono) $$
    Htp Hhk Hck Hrk HP' HrsP HIr with HTMR
  icases rtMeta_pack cl r γA.ph γ hP b st' (metaAfterSave mm k tm) Ir Q $$ [$Hl $HTMR $Hrt] with ⟨Hl, HTMR⟩
  imodintro
  iapply HΦ
  iexists st', ui, ut, ur
  iframe Hl HPr HHk
  isplitl
  · unfold batchLockInv
    iexists (metaAfterSave mm k tm)
    rw [metaAfterSave_fst]
    iframe Hmt Hpend HregF
    isplitl [HTMR Hheld]
    · isplitl [HTMR]; · iexact HTMR
      rw [metaAfterSave_fst]; iexact Hheld
    iapply termOk_after_save $$ Htm Hkd
  · ipureintro
    refine ⟨Hm'.2.2.2.1, ?_⟩
    exact hookTM_saveAtZero st st' mm k tm rtm Hmm Hm'.1 Hm'.2.2.2.2

/-- Direct Interval 1A `hooksSpecHG` producer for `restartPreGate`: consumes `▷ isBackendSG G`
directly (works for ALL `m`, including `m0 > 0` before `R` or `γpre` is released!) and discharges
the optional `confState` write via `□ (□ R -∗ dghostVar γpre DFrac.discard true)`. -/
theorem hooks_rtHeldG_direct [HasExt reflectExt]
    (cl : Cluster) (r : Option Nat) (gBoot : GName)
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W : IProp GF) (b t : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF)
    (Hk H : Data → IProp GF)
    (hHk : ∀ (S : Data) (m : MetaCI), metaIs S m → uint.Z γA.ph.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl r S ∗ □ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢ □ Hk S)
    (hHLast : ∀ st1 st' : BSess, hookLastStep st1 st' → (□ Hk st1.S ⊢ □ H st'.S))
    (I : IProp GF) (J : w64 → IProp GF)
    (bh lg : Loc) (R : IProp GF) (D : Data) (γpre : GName) :
    let Pk := batchLockInv γA (rtMeta cl r γA.ph γ P iprop(Ir ∗ I) Q)
    let Pkh := batchLockInv γA (fun mm => iprop(rtMeta cl r γA.ph γ P Ir Q mm ∗ heldAt γA I J mm.1))
    let G := restartPreGate (GF := GF) P D γpre
    let ix : GoInterfaceOk := ⟨go.GoType.PointerType cindex.consistentIndex.ty, #ci⟩
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooksG R bh ix lg ∗
      □ (□ R -∗ dghostVar γpre DFrac.discard true) ∗
      ▷ isBackendSG G γ P W Pk Pkh iprop(True) b Pr (fun S => iprop(H S ∗ G S)) ∗
      bF go!"batchTx" b ↦□ t ∗
      isCI ci γA.ci (ciSaved gBoot cl γA) ∗ srvTermPos cl ∗ inv applyN (consInv γA TRow.triv Lk) ∗
      regdOrLink γA γ ∗ lkCertHeld γA Lk Pr Hc I J ⊢
      hooksSpecHG G γ P Pk Pkh iprop(True) b t (storage.hooksIface bh) Pr (fun S => iprop(H S ∗ G S)) := by
  intro Pk Pkh G ix
  have hCP : ∀ greg gdn k tm rt, ciSavedAt (GF := GF) gBoot cl greg gdn k tm rt ⊢
      srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt) := by
    intro greg gdn k tm rt
    unfold ciSavedAt
    iintro ⟨Hsc, (⟨%hz, -⟩ | #Hcert)⟩
    · iframe Hsc; ileft; ipureintro; exact hz
    · iframe Hsc; iright; imodintro; iexact Hcert
  iintro ⟨#Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #HRpre, #HbS, #Ht, #Hci, #Htp, #Hinv, #Hrl, #Hlc⟩
  ihave #Hdirty : ▷ □ (□ R -∗ isBackend γ P W Pk b Pr) $$ []
  · inext
    iintro !> #HR
    iapply isBackendS_isBackend γ P W Pk Pkh iprop(True) b Pr (Hk := fun S => iprop(H S ∗ G S))
    iapply isBackendSG_release G γ P W Pk Pkh iprop(True) b Pr (fun S => iprop(H S ∗ G S)) $$ HbS []
    iintro !> %_; iunfold G; iunfold restartPreGate; iright; iapply HRpre $$ HR
  ihave #Hs : ▷ saveReqFk γ P iprop(True) b t ix Pk Pkh Pr Hk $$ []
  · inext
    ihave #HbG : isBackendG G γ P W Pk b Pr $$ []
    · iapply isBackendSG_isBackendG G γ P W Pk Pkh iprop(True) b Pr $$ HbS
    unfold saveReqFk
    iintro !> %st %stop %m %u %Φ !> ⟨Hl, -, Hbl, HPr, %Hpre, Hpay⟩ HΦ
    imod batchLockInv_resolve (Lk := Lk) γA (rtMeta cl r γA.ph γ P iprop(Ir ∗ I) Q) γ P b st stop m u
      $$ [$Hinv $Hrl] Hbl Hl Hpay with ⟨#Hreg, Hbl, Hl, Hpay⟩
    have heqCI : ciSaved (GF := GF) gBoot cl γA = ciSavedAt gBoot cl γA.reg γA.dn := rfl
    iapply (ci_hook_runRtHeldG G cl r (ciSavedAt gBoot cl) hCP
        γA ci γ P W Pk b t hP st Lk Ir Q hQ Pr Hc Hk hHk Pr I J) $$ [] [Hl Hbl HPr]
    · isimp only [heqCI] at Hci
      iframe #
    · iunfold batchLockInv at Hbl
      icases Hbl with ⟨%mm, Hmt, HTM, Hrest⟩
      iunfold rtMeta at HTM
      icases HTM with ⟨Hkey, ⟨HIr, HI⟩, HQ⟩
      iframe Hl HI HPr
      isplitl
      · iunfold batchLockInv; iexists mm; iframe Hmt Hrest
        iunfold rtMeta; iframe Hkey HIr HQ
      ipureintro; exact Hpre
    iintro !> ⟨%st1, %ui, %ut, %ur, Hl, Hbl, HPr, #HHk, %Hr⟩
    iapply HΦ
    iexists st1
    iframe Hl Hbl HPr HHk Hpay
    ipureintro
    exact ⟨hookSaveStep_of_run hH Hr, Hr.1.2.2.2.2.2.2.2.2.2.1, Hr.1.2.2.2.2.2.2.2.2.2.2⟩
  unfold hooksSpecHG
  iright
  iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty, #bh⟩
  isplitr; · ipureintro; exact ⟨rfl, Or.inl (by unfold go_etcd_io.etcd.server.v3.storage.BackendHooks.ty; rfl)⟩
  iintro !> %st %stop %m %u %Φ !> ⟨#HG, Hl, HPk, HPr, %Hpre, Hpay⟩ HΦ
  iapply (storage.BackendHooks.OnPreCommitUnsafe.wp_proofFk schema.wp_MustUnsafeSaveConfStateToBackend backend.batchTxBuffered.wp_UnsafePut
      schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket R γ P W Pk iprop(True) Pr Pr Hk b t bh ix lg st
      Pk Pkh stop m u hH) $$ [Hl HPk HPr Hpay]
  · iframe Hspkg Hbpkg Hsch Hh Hs Hdirty Ht Hl HPk HPr Hpay
    ipureintro; exact Hpre
  iintro !> ⟨%st', Hl, -, HPkh, HPr, ⟨%st1, #HHs, %hz, Hd, %Hst1, %hfk1, %hclm1⟩, Hpay, %Hst⟩
  ihave #HG' : G st'.S $$ []
  · iunfold G at HG
    iunfold G
    iunfold restartPreGate at HG
    iunfold restartPreGate
    icases HG with (%heq | #Hrel)
    · ileft; ipureintro
      have hs' : sData P st'.S = sData P D := Hst.2.2.1.trans heq.1
      have hfk' : fkVals st'.S = fkVals D := by
        rcases Hst1 with rfl | ⟨vb, rfl⟩
        · exact hfk1.trans heq.2.1
        · unfold fkVals
          simp only [BSess.put]
          rw [dget_put, dget_put]
          have h1 : Perennial.EtcdGrove.schema.confStateKeyBytes ≠ go!"finishedCompactRev" := by decide
          have h2 : Perennial.EtcdGrove.schema.confStateKeyBytes ≠ go!"scheduledCompactRev" := by decide
          simp only [h1, h2, and_false, ↓reduceIte]
          exact hfk1.trans heq.2.1
      have hclm' : claimNum (dget st'.S go_etcd_io.etcd.server.v3.storage.schema.metaName
            go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) =
          claimNum (dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
            go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) := by
        rcases Hst1 with rfl | ⟨vb, rfl⟩
        · exact (congrArg claimNum hclm1).trans heq.2.2
        · simp only [BSess.put]
          rw [dget_put]
          have h1 : Perennial.EtcdGrove.schema.confStateKeyBytes ≠
              go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes := by decide
          simp only [h1, and_false, ↓reduceIte]
          exact (congrArg claimNum hclm1).trans heq.2.2
      exact ⟨hs', hfk', hclm'⟩
    · iright; iexact Hrel
  ihave #HH' : □ H st'.S $$ []
  · iapply hHLast st1 st' Hst1 $$ HHs
  iapply HΦ
  iexists st'
  iframe HG' Hl HPkh HPr Hpay
  isplitr
  · iintro !>; isplitr; · iexact HH'
    iexact HG'
  ipureintro; exact Hst

end guardedHooksDirect
end Skel
end etcd_dist

/-! ### Part 2: Linked GH constructors and `wp_bootstrapBackendVseSelTMGH` -/

section linkedTMGH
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

theorem storage.wp_newBackendInGH [HasExt reflectExt] :
    storage.newBackend.specInGH (GF := GF) (hG := hG) :=
  storage.newBackend.wp_proofInGH backend.wp_DefaultBackendConfig config.ServerConfig.wp_BackendPath
    zap.Logger.wp_Info zap.wp_Int' zap.wp_Duration backend.wp_NewInGH

/-- Carry the handoff through the constructor and the opening goroutine. -/
theorem storage.wp_OpenBackendInGHWith [HasExt reflectExt] :
    storage.OpenBackend.specInGHWith (GF := GF) (hG := hG) :=
  storage.OpenBackend.wp_proofInGHWith config.ServerConfig.wp_BackendPath _root_.Perennial.time.wp_Now
    _root_.Perennial.time.wp_Since _root_.Perennial.time.wp_After zap.wp_String zap.wp_Duration zap.Logger.wp_Info
    (storage.newBackend.wp_proofInGHWith backend.wp_DefaultBackendConfig config.ServerConfig.wp_BackendPath
      zap.Logger.wp_Info zap.wp_Int' zap.wp_Duration
      (backend.New.wp_proofInGHWith (backend.newBackend.wp_proofInGHWith
        backend.wp_newBoltLoggerZap backend.BackendConfig.wp_mmapSize backend.zap.wp_NewNop
        backend.zap.wp_String backend.zap.wp_Error backend.zap.Logger.wp_Panic
        backend.wp_newBatchTxBuffered backend.backend.wp_runG bbolt.wp_Open)))

theorem storage.wp_OpenBackendInGH [HasExt reflectExt] :
    storage.OpenBackend.specInGH (GF := GF) (hG := hG) :=
  storage.OpenBackend.wp_proofInGH config.ServerConfig.wp_BackendPath _root_.Perennial.time.wp_Now
    _root_.Perennial.time.wp_Since _root_.Perennial.time.wp_After zap.wp_String zap.wp_Duration
    zap.Logger.wp_Info storage.wp_newBackendInGH

theorem storage.wp_OpenSnapshotBackendInGH [HasExt reflectExt] :
    storage.OpenSnapshotBackend.specInGH (GF := GF) (hG := hG) :=
  storage.OpenSnapshotBackend.wp_proofInGH raftpb.SnapshotMetadata.wp_GetIndexCC
    snap.Snapshotter.wp_DBFilePath fmt.wp_Errorf os.wp_Rename config.ServerConfig.wp_BackendPath
    filepath.wp_Dir storage.wp_syncDir storage.wp_OpenBackendInGH

theorem storage.wp_RecoverSnapshotBackendPrInGH [HasExt reflectExt] :
    storage.RecoverSnapshotBackend.specPrInGH (GF := GF) (hG := hG) :=
  storage.RecoverSnapshotBackend.wp_proofPrInGH schema.wp_ReadConsistentIndex
    raftpb.SnapshotMetadata.wp_GetIndexCC zap.wp_Uint64 zap.Logger.wp_Info backend.backend.wp_Close
    config.ServerConfig.wp_SnapDir snap.wp_New storage.wp_OpenSnapshotBackendInGH

theorem storage.wp_OpenSnapshotBackendInGHWith [HasExt reflectExt] :
    storage.OpenSnapshotBackend.specInGHWith (GF := GF) (hG := hG) :=
  storage.OpenSnapshotBackend.wp_proofInGHWith raftpb.SnapshotMetadata.wp_GetIndexCC
    snap.Snapshotter.wp_DBFilePath fmt.wp_Errorf os.wp_Rename config.ServerConfig.wp_BackendPath
    filepath.wp_Dir storage.wp_syncDir storage.wp_OpenBackendInGHWith

theorem storage.wp_RecoverSnapshotBackendPrInGHWith [HasExt reflectExt] :
    storage.RecoverSnapshotBackend.specPrInGHWith (GF := GF) (hG := hG) :=
  storage.RecoverSnapshotBackend.wp_proofPrInGHWith schema.wp_ReadConsistentIndex
    raftpb.SnapshotMetadata.wp_GetIndexCC zap.wp_Uint64 zap.Logger.wp_Info backend.backend.wp_Close
    config.ServerConfig.wp_SnapDir snap.wp_New storage.wp_OpenSnapshotBackendInGHWith

/-- `wp_bootstrapBackendVseSelTMGH` for any predicate of the error (p2-su-err). -/
theorem wp_bootstrapBackendVseSelTMGHErr (Er : GoInterface → IProp GF) [hA : ErrAny Er] [HasExt reflectExt] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WPre WPost PostEmpty : IProp GF) (PostPair : w64 × w64 → IProp GF) (Tk : w64 → IProp GF)
    (XE : Bool → IProp GF) (hVal : schema.Validate.specErr Er (GF := GF) (hG := hG))
    (hVSE : wal.ValidSnapshotEntries.specVseErr Er (GF := GF) (hG := hG) cfg (fun b => iprop(WPre ∗ XE b))
      WPost PostEmpty PostPair Tk) :
    bootstrapBackend.specVseSelTMGHErr Er (GF := GF) (hG := hG) cfg (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN)
      WPre WPost PostEmpty PostPair Tk XE true := by
  intro _ _
  have hE : (↑applyN : CoPset) ⊆ ((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN :=
    etcd_dist.Skel.setBackend_masks.2.2
  have hMS : bootstrapBackend.metaSnap.lawAtG_TM (GF := GF) true :=
    bootstrapBackend.metaSnap_rdTrueG_TM backend.backend.wp_ReadTxG backend.readTx.wp_RLockG
      backend.readTx.wp_RUnlockG backend.readTx.wp_UnsafeRangeG backend.readTx.wp_UnsafeRangeBLG
      schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
  have hRT0Q : bootstrapBackend.metaRT0Q.lawG (GF := GF) :=
    bootstrapBackend.metaRT0Q_realG backend.backend.wp_ReadTxG backend.readTx.wp_RLockG
      backend.readTx.wp_RUnlockG backend.readTx.wp_UnsafeRangeG
      schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
  have hRS : recoverSnapshot.specVseSelTMGHErr Er (GF := GF) (hG := hG) cfg (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN)
      (fun b => iprop(WPre ∗ XE b)) WPost PostEmpty PostPair Tk :=
    recoverSnapshot.wp_proofVseSelTMGHErr Er cfg (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN) hE
      (fun b => iprop(WPre ∗ XE b)) WPost PostEmpty PostPair Tk
      config.ServerConfig.wp_WALDir hVSE wp_newestSnapshotEntry
      (fun [_] => go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.wp_proof)
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.wp_proof
      proto.CloneWalCs.wp_proof_linked raftpb.SnapshotMetadata.wp_GetIndexCC
      proto.SizeSnapshot.wp_proof_linked raftpb.ConfState.wp_String zap.wp_Uint64 zap.wp_Int'
      zap.wp_String zap.Logger.wp_Info storage.wp_RecoverSnapshotBackendPrInGHWith
      consistentIndex.wp_SetBackend consistentIndex.SetBackend.wp_proofNC consistentIndex.wp_ConsistentIndex
  exact bootstrapBackend.wp_proofVseSelTMGHErr Er cfg (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN) hE
    WPre WPost PostEmpty PostPair Tk XE true
    config.ServerConfig.wp_BackendPath wp_NewConsistentIndex storage.NewBackendHooks.wp_proofG
    storage.wp_OpenBackendInGHWith consistentIndex.SetBackend.wp_proofNC backend.backend.wp_BatchTxG
    schema.wp_CreateMetaBucketG consistentIndex.wp_ConsistentIndex zap.Logger.wp_Info zap.wp_Uint64
    mvcc.api.mvccApi_mvccW_alloc_law_holds hMS hRT0Q hRS backend.backend.wp_Size backend.backend.wp_SizeInUseG
    go_humanize.wp_Bytes zap.wp_Int64 zap.wp_String hVal zap.Logger.wp_Error
    zap.wp_Error backend.backend.wp_CloseG wp_syncBackendDir

/-- Linked `bootstrapBackend.specVseSelTMGH` at `E_swap = ((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN` and `rd = true`. -/
theorem wp_bootstrapBackendVseSelTMGH [HasExt reflectExt] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (WPre WPost PostEmpty : IProp GF) (PostPair : w64 × w64 → IProp GF) (Tk : w64 → IProp GF)
    (XE : Bool → IProp GF)
    (hVSE : wal.ValidSnapshotEntries.specVse (GF := GF) (hG := hG) cfg (fun b => iprop(WPre ∗ XE b))
      WPost PostEmpty PostPair Tk) :
    bootstrapBackend.specVseSelTMGH (GF := GF) (hG := hG) cfg (((⊤ \ ↑ciN) \ ↑etcd_dist.Skel.dataBN) \ ↑cmtN)
      WPre WPost PostEmpty PostPair Tk XE true :=
  wp_bootstrapBackendVseSelTMGHErr errNe cfg WPre WPost PostEmpty PostPair Tk XE
    (schema.Validate.specErr_errNe schema.wp_Validate) (wal.ValidSnapshotEntries.specVseErr_errNe hVSE)

end linkedTMGH

/-! ### Part 3: Real `restartGate_bootOpenLawRPTMGH` / `RFPTMGH` (ZERO `openCertBRRt` / `openCertBRSel`!) -/

namespace etcd_dist
namespace Skel

open Perennial.EtcdGrove.Robust (atCtxD dataBkPath SDK)

section gateOpenLaws
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [bbolt_sem : go_etcd_io.bbolt.Assumptions]
variable [zap_sem : go_uber_org.zap.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go.BasicIntoValInj] [HasExt idIssueExt] [HasExt reflectExt]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

theorem srvHkRowPropIG_openSeedPreGate
    (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams)
    (hH : storage.hooksParams P) (m0 : w64) (hm0 : m0 = π0.m0.1)
    (D : Data) (γpre : GName) (γB : BNames) :
    srvHkRowPropIG (GF := GF) P γr k0 m0 γpre
      (fun S => iprop(openSeedHkI γr k0 γA π0 P γB S ∗ restartPreGate P D γpre S)) := by
  have hbase := srvHkRowPropI_openSeedI (GF := GF) γr k0 γA π0 P hH m0 hm0 γB
  constructor
  · iintro !> #Hpre %S %mm %hm #Hil
    ihave #Ho := hbase.1 $$ %S %mm %hm Hil
    imodintro
    isplitr
    · iexact Ho
    · iunfold restartPreGate; iright; iexact Hpre
  · iintro !> %st1 %st' %hs ⟨#Ho, #Hg⟩
    ihave #Ho' := hbase.2 $$ %st1 %st' %hs Ho
    imodintro
    isplitr
    · iexact Ho'
    · iunfold restartPreGate at Hg
      iunfold restartPreGate
      icases Hg with (%heq | #Hrel)
      · ileft; ipureintro
        rcases hs with rfl | ⟨vb, rfl⟩
        · exact heq
        · refine ⟨?_, ?_, ?_⟩
          · have hs1 : sData P (st1.put mvcc.metaBI Perennial.EtcdGrove.schema.confStateKeyBytes vb false).S =
                sData P st1.S := by
              have hHB : P.HB mvcc.metaBI.name = true := hH.2.1
              apply GMap.ext_iff'.2; intro nk
              rw [sData_lookupD, sData_lookupD]
              by_cases hHBnk : P.HB nk.1 = true
              · simp only [hHBnk, ↓reduceIte]
              · have hn : nk.1 ≠ mvcc.metaBI.name := fun h => hHBnk (by rw [h]; exact hHB)
                have hHBf : P.HB nk.1 = false := Bool.eq_false_iff.mpr hHBnk
                simp only [hHBf, Bool.false_eq_true, ↓reduceIte, BSess.put]
                rw [backend.dget_put, ite_eq_right (fun h => hn h.1.symm)]
            exact hs1.trans heq.1
          · unfold fkVals; simp only [BSess.put]; rw [backend.dget_put, backend.dget_put]
            have h1 : Perennial.EtcdGrove.schema.confStateKeyBytes ≠ go!"finishedCompactRev" := by decide
            have h2 : Perennial.EtcdGrove.schema.confStateKeyBytes ≠ go!"scheduledCompactRev" := by decide
            simp only [h1, h2, _root_.and_false, ↓reduceIte]; exact heq.2.1
          · simp only [BSess.put]; rw [backend.dget_put]
            have h1 : Perennial.EtcdGrove.schema.confStateKeyBytes ≠
                go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes := by decide
            simp only [h1, _root_.and_false, ↓reduceIte]; exact heq.2.2
      · iright; iexact Hrel

/-- Helper: `snap_createR_rt` with `batchWrites` folded into `rtMeta`'s `Ir` slot. -/
theorem snap_createR_rt_bw (cl : Cluster) (r : Option Nat) (lw : GName)
    (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams)
    (D : Data) (W : IProp GF) (hm : metaIs D π0.m0) (hr : metaRaftTermOf D = π0.rk0)
    (hP : ciKeys P) (hrs : π0.rs = γA.ci.rs) (Lk : TLink GF := TLink.triv)
    (Ir : BNames → IProp GF := fun _ => iprop(True))
    (Q : BNames → w64 → IProp GF := fun _ _ => iprop(True))
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True)) :
    dsRt (GF := GF) cl r D ∗ batchWrites lw π0.q π0.m0.1 ⊢
      snapCreateLawTM cl
        (fun π γB P Ir' Q' => rtMeta cl r π γB P iprop(Ir' ∗ batchWrites lw π.q π.m0.1) Q')
        γA π0 P D W Lk Ir Q Pr := by
  iintro ⟨#Hds, Hbw⟩
  iintro #HmS #Hpr #Hinv Hpend Hmt Hck HW HIr HQ HL %γB ⟨Hk, Hc, Hfr⟩
  ihave Hhc : hkcP (GF := GF) (futPhys π0 γB) π0.m0.1 $$ [Hc]
  · iunfold hkcP
    iunfold hkcOwn at Hc
    iexists hkData P D
    iframe Hc
    isplitr
    · ipureintro
      exact ⟨π0.m0, hkMetaIs_of_metaIs hP hm, Int.le_refl _, Int.le_refl _, fun _ => rfl⟩
    iunfold hkcRt; ileft; ipureintro; rw [hkRk_hkData hP]; exact hr
  ihave #HinvF : inv applyN (consInv (GF := GF) (γA.withPh (futPhys π0 γB)) TRow.triv Lk) $$ []
  · rw [show consInv (GF := GF) (γA.withPh (futPhys π0 γB)) TRow.triv Lk = consInv γA TRow.triv Lk from rfl]; iexact Hinv
  ihave #Hlaw : hkcLaw (GF := GF) γB P W (batchLockInv (γA.withPh (futPhys π0 γB))
      (rtMeta cl r (futPhys π0 γB) γB P iprop(Ir γB ∗ batchWrites lw (futPhys π0 γB).q (futPhys π0 γB).m0.1) (Q γB))) $$ []
  · iapply srvHkcLaw_rt (Rw := TRow.triv) cl r (γA.withPh (futPhys π0 γB)) γB P W
      iprop(Ir γB ∗ batchWrites lw (futPhys π0 γB).q (futPhys π0 γB).m0.1) (Q γB) hP rfl rfl rfl (Lk := Lk)
      $$ HinvF Hpr
  icases ck_halves π0.ck _ $$ Hck with ⟨Hck1, Hck2⟩
  ispecialize HIr $$ %γB
  ispecialize HQ $$ %γB
  have hc : ciKeys P ∧ metaIs D (futPhys π0 γB).m0 ∧ metaRaftTermOf D = (futPhys π0 γB).rk0 ∧
      (futPhys π0 γB).bwb = γB.wb ∧ (futPhys π0 γB).bopn = γB.opn ∧ (futPhys π0 γB).hkc = γB.hkc :=
    ⟨hP, hm, hr, rfl, rfl, rfl⟩
  icases HmS $$ %(futPhys π0 γB) %γB %P %D %hc Hk Hfr with ⟨Hk, Hfr, HmB⟩
  ispecialize HmB $$ %(Ir γB) %(Q γB)
  ihave HTM : rtMeta (GF := GF) cl r (futPhys π0 γB) γB P
      iprop(Ir γB ∗ batchWrites lw (futPhys π0 γB).q (futPhys π0 γB).m0.1) (Q γB) (m := π0.m0) $$ [Hk HIr Hbw HQ HL Hck1]
  · iunfold rtMeta
    iframe HIr Hbw HQ HL
    iexists D
    iunfold metaCk
    iunfold metaRkOk
    simp only [futPhys]
    iframe Hk Hck1 Hds
    isplitr; · ipureintro; exact hm
    isplitr; · iexact Hpr
    ileft; ipureintro; exact ⟨trivial, hr⟩
  imod ci_announce (Lk := Lk) γA (futPhys π0 γB) γB
      (rtMeta cl r (futPhys π0 γB) γB P iprop(Ir γB ∗ batchWrites lw (futPhys π0 γB).q (futPhys π0 γB).m0.1) (Q γB))
      π0.m0 rfl rfl rfl hrs
    $$ Hinv Hfr Hpend Hmt HTM Hhc with ⟨Hbl, Hcls, %j, %γc, Htc, #Hidx⟩
  imodintro
  iframe HW Hbl Hlaw
  iunfold snapOpenKR_TM
  iframe Hcls HmB Hck2
  iexists j, γc
  iframe Htc Hidx

/-- `TMh ⊢ TM` release via `rtHeld_release` + `savedWrites_release`. -/
theorem rtMeta_held_to_bw (cl : Cluster) (r : Option Nat) (lw : GName)
    (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (P : BParams) (Ir : IProp GF)
    (Q : w64 → IProp GF) (mm : MetaCI) :
    rtMeta (GF := GF) cl r π γB P Ir Q mm ∗
        heldAt γ (batchWrites lw π.q π.m0.1) (savedWrites lw π.q π.m0.1) mm.1 ⊢
      rtMeta cl r π γB P iprop(Ir ∗ batchWrites lw π.q π.m0.1) Q mm := by
  iintro ⟨Hrt, Hh⟩
  iunfold rtMeta at Hrt
  icases Hrt with ⟨Hkey, HIr, HQ⟩
  iunfold rtMeta
  iframe Hkey HIr HQ
  iunfold heldAt at Hh
  icases Hh with (Hs | ⟨Hb, -⟩)
  · iapply savedWrites_release lw π.q π.m0.1 mm.1 $$ Hs
  · iexact Hb

/-- `rtMeta ... (Ir ∗ batchWrites ...)` preserves `metaIs` on `hkOwn`. -/
theorem rtMeta_bw_hkData_metaIs (cl : Cluster) (r : Option Nat) (lw : GName)
    (π : ApplyPhys) (γB : BNames) (P : BParams) (Ir : IProp GF) (Q : w64 → IProp GF)
    (mm : MetaCI) (D0 : Data) (hP : ciKeys P) :
    rtMeta (GF := GF) cl r π γB P iprop(Ir ∗ batchWrites lw π.q π.m0.1) Q mm ∗ hkOwn γB (hkData P D0) ⊢
      rtMeta cl r π γB P iprop(Ir ∗ batchWrites lw π.q π.m0.1) Q mm ∗ hkOwn γB (hkData P D0) ∗ ⌜metaIs D0 mm⌝ :=
  rtMeta_hkData_metaIs cl r π γB P iprop(Ir ∗ batchWrites lw π.q π.m0.1) Q mm D0 hP

/-- I-B, I-L, I-S, I-W, I-F. **Real `bootOpenLawRPTMGH` with ZERO `openCertBRRt` / `openCertBRSel`
assumptions**: allocates `restartOpenGateInv` inside `openPreRGH` once `γB` is known, discharges
`hooksOkGH` via `hooks_rtHeldG_direct` + `lkCertHeld_crLinkI`, discharges `kbIcMRH` via Option B
`restartGate_commitLaw_rt_lc`, and seeds `restartPreGate` and `srvPrI`. -/
theorem restartGate_bootOpenLawRPTMGH [HasExt reflectExt]
    (c : DataNU) (γc γb ρ : GName) (tag : Option Nat) (gic gout γo : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (γr : ReadNames) (k0 : Nat) (lw γil : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (R : IProp GF) (γpre γcl : GName) (D : Data) (A0 : List EntryModel)
    (hQ : ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b))
    (hlim : 0 < sint.Z (storage.openLimit cfg) ∧ sint.Z (storage.openLimit cfg) ≤ 2 ^ 57)
    (hfacts : γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0 ∧
      γr.kv.ch0 = apply.alarmChain true false false ∧ γr.kv.log0 = [[], []] ∧ γr.kv.lt.mt = c.γ.mt)
    (hA0len : uint.nat (metaIdx D) = A0.length)
    (hDclm : claimOfP (bootP (storage.openLimit cfg)) D = kvClaim γr.kv A0)
    (hStOk : imageStOk (kvModel γr.kv A0) (crevOf γr.kv A0)) :
    let P := bootP (storage.openLimit cfg)
    let tag' := openTag tag (uint.nat (metaIdx D))
    let Lk : TLink GF := crLink γr lw k0 γil
    let md : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF := fun γA π0 =>
      restartPendingMd c γc γb ρ tag γA π0 (1 : Qp).half.half gic gout γo
    let G : ApplyNames → ApplyPhys → BNames → Data → IProp GF := fun _ _ _ => restartPreGate P D γpre
    let TM : ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      fun π γB P Ir' Q' => rtMeta c.cl tag' π γB P iprop(Ir' ∗ batchWrites lw π.q π.m0.1) Q'
    let TMh : ApplyNames → ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      fun γA π γB P Ir' Q' mm =>
        iprop(rtMeta c.cl tag' π γB P Ir' Q' mm ∗ heldAt γA (batchWrites lw π.q π.m0.1) (savedWrites lw π.q π.m0.1) mm.1)
    let ExOut : ApplyNames → ApplyPhys → GName → BNames → IProp GF :=
      fun γA π0 gx γB => restartOpenGateInv γr γA π0 γB P gx ρ γpre γcl lw D A0
    bootClosed γb ∗ dbCertS c.γ tag D ∗ srvRLogLb γr.raft A0 ∗ srvRaftLogInv γr.raft ∗ kvInv γr.raft γr.kv ∗
      □ (□ R -∗ dghostVar γpre DFrac.discard true) ∗
      dghostVar γpre (DFrac.own (1 : Qp).half) false ∗
      dghostVar γcl (DFrac.own (1 : Qp).half) (none : GateRel) ∗
      dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) ⊢
      bootOpenLawRPTMGH R c.cl (fun gBoot γA => ciSaved gBoot c.cl γA) G TM TMh P md D Lk Ir Q
        (fun γA => srvPrI γr k0 γA.ph.ls)
        (fun Hk => ∀ γB, srvHkRowPropIG P γr k0 (metaIdx D) γpre (Hk γB))
        ExOut := by
  intro P tag' Lk md G TM TMh ExOut
  have hbp0 := bootKB_P Classical.ofNonempty null 0 (storage.openLimit cfg) hlim.1 hlim.2
  rw [bootKB_P_eq] at hbp0
  obtain ⟨hbp, hP, hH, hWf, -, hlpP, halP, hauP, hauuP, haurP, hmbP, hmrP, hclP⟩ := hbp0
  have hclaim : P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true := by
    simp only [P, bootP, BParams.hk]; decide
  have hc : γr.raft = ⟨c.γ, [], W64 0⟩ := by
    cases h : γr.raft with
    | mk r' pre' ai0' =>
      simp only [h] at hfacts; rcases hfacts with ⟨rfl, rfl, rfl, -⟩; rfl
  have hpin : RestartTmp.kvPin c.γ γr.kv :=
    ⟨hfacts.2.2.2.1, hfacts.2.2.2.2.1, hfacts.2.2.2.2.2.1, hfacts.2.2.2.2.2.2⟩
  have hcl : γr.raft.raft.cl = c.cl := by rw [hc]
  iintro ⟨#Hcl, #HcertD, #HA0, #Hlog, #Hkv, #HRpre, HpreH, HclH, Hlw8⟩
  iunfold bootOpenLawRPTMGH
  iintro %gBoot %γA %π0 %gx %bh %ci %lgh %hm #Hspkg #Hbpkg #Hsch #Hcpkg #Hbh #Hci #Htp #Hinv
  have hmiD : metaIdx D = π0.m0.1 := metaIdx_of_metaIs hm
  imodintro
  iexists (fun γB S => iprop(openSeedHkI γr k0 γA π0 P γB S ∗ restartPreGate P D γpre S))
  isplitr
  · ipureintro; intro γB
    exact srvHkRowPropIG_openSeedPreGate γr k0 γA π0 P hH (metaIdx D) hmiD D γpre γB
  isplitr
  · -- `hooksOkGH` via `hooks_rtHeldG_direct` + `lkCertHeld_crLinkI`
    iunfold backend.hooksOkGH
    iintro !> %γB %b %t #HbS #Ht
    let γF := γA.withPh (futPhys π0 γB)
    ihave #HinvF : inv applyN (consInv (GF := GF) γF TRow.triv Lk) $$ []
    · iExactEq Hinv; rfl
    ihave #HciF : isCI ci γF.ci (ciSaved gBoot c.cl γF) $$ []
    · iExactEq Hci; rfl
    ihave #HrlF : regdOrLink (GF := GF) γF γB $$ []
    · iunfold regdOrLink; iright; ipureintro; exact ⟨rfl, rfl⟩
    ihave #HlcF : lkCertHeld (GF := GF) γF Lk (srvPrI γr k0 γF.ph.ls)
        (ilCertI γr k0 (uint.nat γF.ph.m0.1))
        (batchWrites lw γF.ph.q γF.ph.m0.1) (savedWrites lw γF.ph.q γF.ph.m0.1) $$ []
    · iapply lkCertHeld_crLinkI γF γr lw k0 γil $$ Hlog
    iapply (hooks_rtHeldG_direct c.cl tag' gBoot γF ci γB P (mvcc.api.mvccW gx) b t hP hH Lk
        (Ir γB) (Q γB) (hQ γB) (srvPrI γr k0 γF.ph.ls) (ilCertI γr k0 (uint.nat γF.ph.m0.1))
        (openSeedHkI γr k0 γA π0 P γB) (openSeedHkI γr k0 γA π0 P γB)
        (fun S m hmS _ => by
          have he : bkImage.metaIdxOf S = m.1 := by rw [← metaIdx_of_metaIs hmS]; rfl
          iintro ⟨-, #H⟩ !>
          iunfold openSeedHkI
          icases H with (#Hc | #Hr)
          · ileft; rw [he]; iexact Hc
          · iright; iexact Hr)
        (fun st1 st' hs => by
          rcases hs with rfl | ⟨vb, rfl⟩
          · exact .rfl
          have hv : rbData P (st1.put mvcc.metaBI Perennial.EtcdGrove.schema.confStateKeyBytes vb false).S =
              rbData P st1.S := rbData_put_other st1 _ _ _ false hH.2.2.2.2
          have hi : bkImage.metaIdxOf
              (st1.put mvcc.metaBI Perennial.EtcdGrove.schema.confStateKeyBytes vb false).S =
              bkImage.metaIdxOf st1.S := by
            unfold bkImage.metaIdxOf; simp only [BSess.put]; rw [dget_put]
            have hk : Perennial.EtcdGrove.schema.confStateKeyBytes ≠
                go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes := by decide
            simp [hk]
          unfold openSeedHkI; rw [hv, hi])
        (batchWrites lw γF.ph.q γF.ph.m0.1) (savedWrites lw γF.ph.q γF.ph.m0.1)
        bh lgh R D γpre)
    iframe Hspkg Hbpkg Hsch Hcpkg Hbh HRpre HbS Ht HciF Htp HinvF HrlF HlcF
  isplitl [HpreH HclH Hlw8]
  · -- Linear `∀ i0 γB, srvLockQ ... ={⊤}=∗ srvLockQ ... ∗ kbIcMRH ∗ G ∗ ExOut`
    iintro %i0 %γB Hq
    imod restartOpenGateInv_alloc γr γA π0 γB P gx ρ γpre γcl lw D A0 ⊤ $$ [$HpreH $HclH $Hlw8] with #Hgate
    icases srvFloor_open π0.q D π0.m0 hm $$ Hq with ⟨Hq, #Hlast⟩
    imodintro
    iframe Hq Hgate
    isplitr
    · iunfold backend.kbIcMRH
      iunfold backend.kbIcMR
      dsimp only [md, restartPendingMd, BModeF.at]
      iexists savedLast π0.q (uint.nat (metaIdx D))
      isplitr; · ipureintro; intro; infer_instance
      isplitr; · iunfold savedLast; iframe Hlast; ipureintro; exact Nat.le_refl _
      iintro !> ⟨%path, %hns⟩
      let bk0 : mvcc.KBReal := bootKB γB null gx (storage.openLimit cfg)
      have hbkP : bk0.P = P := bootKB_P_eq γB null gx (storage.openLimit cfg)
      have hP' : ciKeys bk0.P := by rw [hbkP]; exact hP
      have hbp' : mvcc.bridgeParams bk0.P := by rw [hbkP]; exact hbp
      have hp' : ∀ b ∈ mvcc.restBuckets, bk0.P.RB b = true := schema.kb_RB bk0
      have hcl' : bk0.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
          go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true := by rw [hbkP]; exact hclaim
      have hDclm' : claimOfP bk0.P D = kvClaim γr.kv A0 := by rw [hbkP]; exact hDclm
      have hlaw := restartGate_commitLaw_rt_lc
        mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds
        c γc γb ρ tag γr k0 γA π0 bk0 γpre γcl lw γil (1 : Qp).half.half (Ir γB) (Q γB)
        path hns hP' hbp' hp' hcl' hc hpin A0 D hm hA0len hDclm' hStOk
      ihave #Hgate' : restartOpenGateInv γr γA π0 bk0.γB bk0.P bk0.gx ρ γpre γcl lw D A0 $$ []
      · rw [hbkP]; iExactEq Hgate; rfl
      ihave #Hlaw' := hlaw $$ [$Hgate' $HcertD $HA0 $Hlog $Hcl $Hinv]
      iExactEq Hlaw'
      rw [hbkP]; rfl
    · iapply restartPreGate_init
  · -- Persistent `Pr` seed via `srvPrI_recv`
    iintro !> %γB Hls
    let kb0 : mvcc.KBReal := bootKB γB null gx (storage.openLimit cfg)
    have hkbP : kb0.P = P := bootKB_P_eq γB null gx (storage.openLimit cfg)
    ihave #Himg : srvImageM (GF := GF) γr.raft.raft π0.m0.1 D $$ []
    · ihave #HcD := HcertD
      iunfold dbCertS at HcD
      icases HcD with ⟨#Himg, -, -⟩
      iunfold srvImageM
      irevert Himg
      rw [hmiD, hc]
      iintro #Himg; iexact Himg
    rw [← hkbP]
    iapply (srvPrI_recv γr k0 kb0 D π0.m0.1 π0.ls hfacts.2.1 hfacts.2.2.1
      hfacts.2.2.2.1 hfacts.2.2.2.2.1 hfacts.2.2.2.2.2.1)
    iframe Himg Hlog Hkv Hls

/-- I-B, I-L, I-S, I-W, I-F. **Real `bootOpenLawRFPTMGH` (snapshot recovery open) with ZERO
`openCertBRRt` / `openCertBRSel` assumptions**. -/
theorem restartGate_bootOpenLawRFPTMGH [HasExt reflectExt]
    (c : DataNU) (γc γb ρ : GName) (tag : Option Nat) (gic gout γo : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (γr : ReadNames) (k0 : Nat) (lw γil : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (R : IProp GF) (γpre γcl : GName) (D : Data) (A0 : List EntryModel)
    (hQ : ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b))
    (hlim : 0 < sint.Z (storage.openLimit cfg) ∧ sint.Z (storage.openLimit cfg) ≤ 2 ^ 57)
    (hfacts : γr.raft.raft = c.γ ∧ γr.raft.pre = [] ∧ γr.raft.ai0 = W64 0 ∧ γr.kv.c0 = W64 0 ∧
      γr.kv.ch0 = apply.alarmChain true false false ∧ γr.kv.log0 = [[], []] ∧ γr.kv.lt.mt = c.γ.mt)
    (hA0len : uint.nat (metaIdx D) = A0.length)
    (hDclm : claimOfP (bootP (storage.openLimit cfg)) D = kvClaim γr.kv A0)
    (hStOk : imageStOk (kvModel γr.kv A0) (crevOf γr.kv A0)) :
    let P := bootP (storage.openLimit cfg)
    let tag' := openTag tag (uint.nat (metaIdx D))
    let Lk : TLink GF := crLink γr lw k0 γil
    let bm : ApplyNames → ApplyPhys → Fs.Ino → BModeF HasLC.hasLC GF := fun γA π0 _ =>
      restartPendingMd c γc γb ρ tag γA π0 (1 : Qp).half.half gic gout γo
    let G : ApplyNames → ApplyPhys → BNames → Data → IProp GF := fun _ _ _ => restartPreGate P D γpre
    let TM : ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      fun π γB P Ir' Q' => rtMeta c.cl tag' π γB P iprop(Ir' ∗ batchWrites lw π.q π.m0.1) Q'
    let TMh : ApplyNames → ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
      fun γA π γB P Ir' Q' mm =>
        iprop(rtMeta c.cl tag' π γB P Ir' Q' mm ∗ heldAt γA (batchWrites lw π.q π.m0.1) (savedWrites lw π.q π.m0.1) mm.1)
    let ExOut : ApplyNames → ApplyPhys → GName → BNames → IProp GF :=
      fun γA π0 gx γB => restartOpenGateInv γr γA π0 γB P gx ρ γpre γcl lw D A0
    bootClosed γb ∗ dbCertS c.γ tag D ∗ srvRLogLb γr.raft A0 ∗ srvRaftLogInv γr.raft ∗ kvInv γr.raft γr.kv ∗
      □ (□ R -∗ dghostVar γpre DFrac.discard true) ∗
      dghostVar γpre (DFrac.own (1 : Qp).half) false ∗
      dghostVar γcl (DFrac.own (1 : Qp).half) (none : GateRel) ∗
      dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) ⊢
      bootOpenLawRFPTMGH R c.cl (fun gBoot γA => ciSaved gBoot c.cl γA) G TM TMh P bm D Lk Ir Q
        (fun γA => srvPrI γr k0 γA.ph.ls)
        (fun Hk => ∀ γB, srvHkRowPropIG P γr k0 (metaIdx D) γpre (Hk γB))
        ExOut := by
  intro P tag' Lk bm G TM TMh ExOut
  iintro H
  ihave Hrp := restartGate_bootOpenLawRPTMGH c γc γb ρ tag gic gout γo cfg γr k0 lw γil Ir Q R γpre γcl D A0
    hQ hlim hfacts hA0len hDclm hStOk $$ H
  iunfold bootOpenLawRPTMGH at Hrp
  iunfold bootOpenLawRFPTMGH
  iintro %gBoot %γA %π0 %gx %bh %ci %lgh %hm #Hspkg #Hbpkg #Hsch #Hcpkg #Hbh #Hci #Htp #Hinv
  imod Hrp $$ %gBoot %γA %π0 %gx %bh %ci %lgh %hm Hspkg Hbpkg Hsch Hcpkg Hbh Hci Htp Hinv
    with ⟨%Hk, %hHk, #Hhooks, Hcert, #Hseed⟩
  imodintro
  iexists Hk
  iframe Hhooks Hseed
  isplitr; · ipureintro; exact hHk
  iintro %_ %i0 %γB Hq
  iapply Hcert $$ %i0 %γB Hq

end gateOpenLaws

/-! ### Part 4: Real restart caller `dataR.bootstrapBackend_holdsB_RtWired` & `X04.restart_backend_RtWired`
(ZERO `openCertBRRt` / `openCertBRSel` assumptions!) -/

section specRtWiredSec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go.BasicIntoValInj] [HasExt idIssueExt]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-L, I-S, I-W, I-F. Full guarded + distinct-`Pkh` restart backend contract at `crLink`,
`ciSaved gBoot`, `rtClaimRow` (`TM`) vs `heldClaimRow` (`TMh`), `restartOpenGateInv`, `lastWriteHalf`,
`monoNatLbOwn gBoot 0`, and `selectedRestartActive` — with ZERO `openCertBRRt`/`openCertBRSel` assumptions! -/
abbrev dataR.bootstrapBackend.specRtWired
    (R : ImgR GF) (W : RestartWI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (γ : SrvRaft) (k0 : Nat) (S : GName → GName → IProp GF) (rd : Bool) (q : Qp)
    (Qd : GName → ApplyNames → GName → GName → BNames → Fs.Ino → backend.Data → IProp GF) : Prop :=
  letI : GooseLocalGS GF := hG.goose_localGS
  ∀ (ρo : ReqNames) (N : Nat) (γw γd γf lw γil : GName) (Ir : backend.BNames → IProp GF),
    N + 7 + bootWB ≤ backend.wbInit →
    let γr : ReadNames := readNamesAt γ ρo
    let Lk : TLink GF := crLink γr lw k0 γil
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        ⌜bootCfgOk cfg ∧ cfg.UnsafeNoFsync' = false ∧ storage.dbOpensOk⌝ ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos γ.cl ∗
        ⌜RestartTmp.kvPin γ ρo.rd.kv⌝ ∗ □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗ □ kvInv ⟨γ, [], W64 0⟩ ρo.rd.kv ∗
        £ 8 ∗ S γd γf ∗ R.CodeW hG.goose_localGS γw γf ∗ □ W.sdAt γw γd γf ∗
        memberReceipt R hG.goose_localGS γw γd ∗ Lk.B ∗
        dghostVar lw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗
        □ (∀ γB : backend.BNames, Ir γB) }}
      (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        ⌜err ≠ GoInterface.nil⌝ ∨
        (⌜err = GoInterface.nil⌝ ∗ R.CodeW hG.goose_localGS γw γf ∗
          ∃ (gBoot : GName) (bk : bootstrappedBackend) (γA : ApplyNames) (π0 : ApplyPhys)
            (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data) (i0 : Fs.Ino) (r : Option Nat)
            (so : Option SnapC) (A : List EntryModel) (u : Bool)
            (Hk : backend.Data → IProp GF)
            (ρ γpre γcl : GName) (Rhk : IProp GF),
            bkl ↦ bk ∗ ⌜bk.beExist' = true ∧ bootBackendDataR γA Dn ∧ γA.m0.1 = metaIdx Dn ∧
              γA.ph = futPhys π0 d.γB ∧ d.P = bootP (storage.openLimit cfg)⌝ ∗
            snapOptCC bk.snapshot' (DFrac.own 1) so ∗ ⌜recoveredSnapShape so⌝ ∗
            □ (W.newestR γw (snapPairOf (so.map SnapC.model)) ∨ W.tornR γw) ∗
            ⌜uint.nat (snapPairOf (so.map SnapC.model)).1 ≤ uint.nat (metaIdx Dn)⌝ ∗
            backend.wbTok d.γB ∗
            lastWriteHalf γA.ph.q γA.ph.m0.1 ∗
            restartOpenGateInv γr γA π0 d.γB d.P d.gx ρ γpre γcl lw Dn A ∗
            dghostVar γpre (DFrac.own (1 : Qp).half) false ∗
            dghostVar γcl (DFrac.own (1 : Qp).half) (none : GateRel) ∗
            □ (dghostVar γpre DFrac.discard true -∗ □ Rhk) ∗
            dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) ∗
            dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) ∗
            dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) ∗
            bootBackendRowsRXQSG Rhk cfg bk gBoot
              (fun π γB P Ir' Q' => rtMeta γ.cl r π γB P iprop(Ir' ∗ batchWrites lw π.q π.m0.1) Q')
              γA q cil d γ.cl
              (∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)
              (Lk := Lk) (rd := rd) ∗
            bootBackendNewInMSelTMGH (fun _ => restartPreGate d.P Dn γpre)
              (fun π γB P Ir' Q' => rtMeta γ.cl r π γB P iprop(Ir' ∗ batchWrites lw π.q π.m0.1) Q')
              (fun π γB P Ir' Q' mm => iprop(rtMeta γ.cl r π γB P Ir' Q' mm ∗
                heldAt γA (batchWrites lw π.q π.m0.1) (savedWrites lw π.q π.m0.1) mm.1))
              N γA d Dn (some i0) (Ir := Ir)
              (Pr := srvPrI γr k0 γA.ph.ls) (Hk := Hk) ∗
            ⌜srvHkRowPropIG d.P γr k0 γA.m0.1 γpre Hk⌝ ∗
            bootMetaAtRT0Q γA d.γB d.P d.be bk.be' ∗
            □ RestartTmp.dbCert γ r Dn ∗
            (□ ∀ j, ⌜r = some j⌝ → R.WLb hG.goose_localGS γf j ∨ ImgR.NRB R hG.goose_localGS γf) ∗
            □ R.SD hG.goose_localGS γd γf (uint.nat (metaIdx Dn)) ∗
            ⌜uint.nat (metaIdx Dn) = A.length ∧ imageRestAtOn ρo.rd.kv γ.boot (metaIdx Dn) A A Dn ∧
              imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) ∧
              (claimNum (backend.dget Dn go_etcd_io.etcd.server.v3.storage.schema.metaName
                go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρo.rd.kv A ∧ mvcc.svKeyOk Dn) ∧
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
            (⌜∃ id, γ.vs = [id]⌝ -∗
              snapshotAtOpen {bootKB d.γB null d.gx (storage.openLimit cfg) with cm := true}
                (batchLockInv γA (rtMeta γ.cl r γA.ph d.γB (bootP (storage.openLimit cfg))
                  iprop(Ir d.γB ∗ batchWrites lw γA.ph.q γA.ph.m0.1) (fun _ => iprop(True))))
                (srvPrI γr k0 γA.ph.ls)) ∗
            Qd ρ γA γd γf d.γB i0 Dn) }}

/-- `dataR.bootstrapBackend.specRtWired` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`): at `errNe` it is that text (p2-su-err). -/
abbrev dataR.bootstrapBackend.specRtWiredErr (Er : GoInterface → IProp GF)
    (R : ImgR GF) (W : RestartWI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (γ : SrvRaft) (k0 : Nat) (S : GName → GName → IProp GF) (rd : Bool) (q : Qp)
    (Qd : GName → ApplyNames → GName → GName → BNames → Fs.Ino → backend.Data → IProp GF) : Prop :=
  letI : GooseLocalGS GF := hG.goose_localGS
  ∀ (ρo : ReqNames) (N : Nat) (γw γd γf lw γil : GName) (Ir : backend.BNames → IProp GF),
    N + 7 + bootWB ≤ backend.wbInit →
    let γr : ReadNames := readNamesAt γ ρo
    let Lk : TLink GF := crLink γr lw k0 γil
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        ⌜bootCfgOk cfg ∧ cfg.UnsafeNoFsync' = false ∧ storage.dbOpensOk⌝ ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos γ.cl ∗
        ⌜RestartTmp.kvPin γ ρo.rd.kv⌝ ∗ □ srvRaftLogInv ⟨γ, [], W64 0⟩ ∗ □ kvInv ⟨γ, [], W64 0⟩ ρo.rd.kv ∗
        £ 8 ∗ S γd γf ∗ R.CodeW hG.goose_localGS γw γf ∗ □ W.sdAt γw γd γf ∗
        memberReceipt R hG.goose_localGS γw γd ∗ Lk.B ∗
        dghostVar lw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗
        □ (∀ γB : backend.BNames, Ir γB) }}
      (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #true))
    {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
        Er err ∨
        (⌜err = GoInterface.nil⌝ ∗ R.CodeW hG.goose_localGS γw γf ∗
          ∃ (gBoot : GName) (bk : bootstrappedBackend) (γA : ApplyNames) (π0 : ApplyPhys)
            (cil : Loc) (d : mvcc.KBReal) (Dn : backend.Data) (i0 : Fs.Ino) (r : Option Nat)
            (so : Option SnapC) (A : List EntryModel) (u : Bool)
            (Hk : backend.Data → IProp GF)
            (ρ γpre γcl : GName) (Rhk : IProp GF),
            bkl ↦ bk ∗ ⌜bk.beExist' = true ∧ bootBackendDataR γA Dn ∧ γA.m0.1 = metaIdx Dn ∧
              γA.ph = futPhys π0 d.γB ∧ d.P = bootP (storage.openLimit cfg)⌝ ∗
            snapOptCC bk.snapshot' (DFrac.own 1) so ∗ ⌜recoveredSnapShape so⌝ ∗
            □ (W.newestR γw (snapPairOf (so.map SnapC.model)) ∨ W.tornR γw) ∗
            ⌜uint.nat (snapPairOf (so.map SnapC.model)).1 ≤ uint.nat (metaIdx Dn)⌝ ∗
            backend.wbTok d.γB ∗
            lastWriteHalf γA.ph.q γA.ph.m0.1 ∗
            restartOpenGateInv γr γA π0 d.γB d.P d.gx ρ γpre γcl lw Dn A ∗
            dghostVar γpre (DFrac.own (1 : Qp).half) false ∗
            dghostVar γcl (DFrac.own (1 : Qp).half) (none : GateRel) ∗
            □ (dghostVar γpre DFrac.discard true -∗ □ Rhk) ∗
            dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) ∗
            dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) ∗
            dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate) ∗
            bootBackendRowsRXQSG Rhk cfg bk gBoot
              (fun π γB P Ir' Q' => rtMeta γ.cl r π γB P iprop(Ir' ∗ batchWrites lw π.q π.m0.1) Q')
              γA q cil d γ.cl
              (∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)
              (Lk := Lk) (rd := rd) ∗
            bootBackendNewInMSelTMGH (fun _ => restartPreGate d.P Dn γpre)
              (fun π γB P Ir' Q' => rtMeta γ.cl r π γB P iprop(Ir' ∗ batchWrites lw π.q π.m0.1) Q')
              (fun π γB P Ir' Q' mm => iprop(rtMeta γ.cl r π γB P Ir' Q' mm ∗
                heldAt γA (batchWrites lw π.q π.m0.1) (savedWrites lw π.q π.m0.1) mm.1))
              N γA d Dn (some i0) (Ir := Ir)
              (Pr := srvPrI γr k0 γA.ph.ls) (Hk := Hk) ∗
            ⌜srvHkRowPropIG d.P γr k0 γA.m0.1 γpre Hk⌝ ∗
            bootMetaAtRT0Q γA d.γB d.P d.be bk.be' ∗
            □ RestartTmp.dbCert γ r Dn ∗
            (□ ∀ j, ⌜r = some j⌝ → R.WLb hG.goose_localGS γf j ∨ ImgR.NRB R hG.goose_localGS γf) ∗
            □ R.SD hG.goose_localGS γd γf (uint.nat (metaIdx Dn)) ∗
            ⌜uint.nat (metaIdx Dn) = A.length ∧ imageRestAtOn ρo.rd.kv γ.boot (metaIdx Dn) A A Dn ∧
              imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) ∧
              (claimNum (backend.dget Dn go_etcd_io.etcd.server.v3.storage.schema.metaName
                go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρo.rd.kv A ∧ mvcc.svKeyOk Dn) ∧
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
            (⌜∃ id, γ.vs = [id]⌝ -∗
              snapshotAtOpen {bootKB d.γB null d.gx (storage.openLimit cfg) with cm := true}
                (batchLockInv γA (rtMeta γ.cl r γA.ph d.γB (bootP (storage.openLimit cfg))
                  iprop(Ir d.γB ∗ batchWrites lw γA.ph.q γA.ph.m0.1) (fun _ => iprop(True))))
                (srvPrI γr k0 γA.ph.ls)) ∗
            Qd ρ γA γd γf d.γB i0 Dn) }}

end specRtWiredSec

section holdsBRtWired
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [bbolt_sem : go_etcd_io.bbolt.Assumptions]
variable [zap_sem : go_uber_org.zap.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go.BasicIntoValInj] [HasExt idIssueExt] [HasExt reflectExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

theorem selectedRestartActiveAt_forget (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (γB : BNames) (i : Fs.Ino) (a : w64) (γ : ApplyNames) (ρ : GName) :
    selectedRestartActiveAt c img eqD L γd γf WLb γB i a γ ρ ⊢
      selectedRestartActive c img eqD L γd γf WLb γB i a γ := by
  iintro H
  iunfold selectedRestartActiveAt at H
  icases H with ⟨Hrun, Hmem⟩
  iunfold selectedRestartActive
  iframe Hmem
  iunfold selectedRestartRunCode
  iexists ρ
  icases Hrun with ⟨%g, %u, %r, Hx, Hs, Hv, Hw, -⟩
  iexists g, u, r; iframe Hx Hs Hv Hw

/-- `dataR.bootstrapBackend_holdsB_RtWired` for any predicate of the error (p2-su-err). -/
theorem dataR.bootstrapBackend_holdsB_RtWiredErr (Er : GoInterface → IProp GF) [HasExt reflectExt]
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
    (hSpecVseTMGH : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γw γd γf,
        EtcdGrove.bootstrapBackend.specVseSelTMGHErr Er (GF := GF) cfg (((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN)
          iprop(W.sdAt γw γd γf ∗ R.CodeW (atCtxD L) γw γf)
          (R.CodeW (atCtxD L) γw γf)
          iprop(False)
          (fun s => iprop(□ (W.newestR γw s ∨ W.tornR γw)))
          (fun j => iprop(SDK (bkImage.srvSnapSd c.γsd γf) (uint.nat j) ∨ snapSaved c.γsd j))
          (fun b => iprop(⌜b = true⌝)) rd)
    (hEx : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      EtcdGrove.bootstrapBackend.existHalfIff.law (GF := GF)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
      dataStoreB c img eqD L g γd γf (WLb L γf) ∗ □ bootClosed g.γb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
      (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ runPermitB γf ∗ snapHB c L g ss)
    dataR.bootstrapBackend.specRtWiredErr Er R W cfg γ k0 S rd (1 : Qp).half.half
      (selectedRestartQdDf c img eqD WLb L rd) := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  haveI := hT
  haveI := hR
  have hγcl : c.γ.cl = γ.cl := by rw [← hγreg]
  have hγboot : c.γ.boot = γ.boot := by rw [← hγreg]
  have hγmt : c.γ.mt = γ.mt := by rw [← hγreg]
  dsimp only
  intro ρo N γw γd γf lw γil Ir hwb
  iintro %Φ ⟨#Hpkg, #Hz, %hcfg, Hfg, #Hvoff, #Htp, %hPin, #Hsrl, #Hkv, Hlc, HS, Hcw, #HsdAt, Hrcpt, HLB, HlwHalf, #HIr⟩ HΦ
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
  have hciP : ciKeys (bootP (storage.openLimit cfg)) := by
    have hp0 := bootKB_P Classical.ofNonempty null 0 (storage.openLimit cfg) hlim.1 hlim.2
    rw [bootKB_P_eq] at hp0; exact hp0.2.1
  have hclaimP : (bootP (storage.openLimit cfg)).hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true := by
    simp only [bootP, BParams.hk]; decide
  have hbpP : mvcc.bridgeParams (bootP (storage.openLimit cfg)) := by
    have hp0 := bootKB_P Classical.ofNonempty null 0 (storage.openLimit cfg) hlim.1 hlim.2
    rw [bootKB_P_eq] at hp0; exact hp0.1
  -- Split `dghostVar lw (1/2) none` into four `1/8` shares
  have hsp1 := dghostVar_split (GF := GF) lw (none : Option SrvLate)
    (DFrac.own (1 : Qp).half.half) (DFrac.own (1 : Qp).half.half)
  rw [DFrac.op_own, Qp.half_add_half] at hsp1
  icases hsp1 $$ HlwHalf with ⟨HlwA, HlwB⟩
  have hsp2 := dghostVar_split (GF := GF) lw (none : Option SrvLate)
    (DFrac.own (1 : Qp).half.half.half) (DFrac.own (1 : Qp).half.half.half)
  rw [DFrac.op_own, Qp.half_add_half] at hsp2
  icases hsp2 $$ HlwA with ⟨Hlw1, Hlw2⟩
  icases hsp2 $$ HlwB with ⟨Hlw3, Hlw4⟩
  ihave #Hmem : bornMember c L γd $$ [Hrcpt]
  · iapply hMem γw γd $$ Hrcpt
  icases hWlbPost γw γf $$ Hcw with ⟨Hcw, #HwlPost⟩
  icases hFloorNz γw γf $$ Hcw with ⟨Hcw, #Hfz⟩
  icases HS with ⟨%g, %ss, #Hs, #HclB, Hv, ⟨%pv, Hpc⟩, Hpermit, Hsnap⟩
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
  have hD0clmP : claimOfP (bootP (storage.openLimit cfg)) D0 = kvClaim γr'.kv A0 := by
    unfold claimOfP; simp only [hkData_lookup, hclaimP, ↓reduceIte]; exact hClm0.1
  imod dghostVar_alloc (GF := GF) false with ⟨%ρ0, Hl0⟩
  ihave Hl0 : srvLive ρ0 $$ [Hl0]; · iunfold srvLive; iexact Hl0
  imod tokQ_alloc_cell L with ⟨%γo, Ho, Hbind0⟩
  imod mono_nat_own_alloc (GF := GF) (uint.nat (metaIdx D0)) with ⟨%γc, Hcap, -⟩
  let Out0 : Data → IProp GF := pendingOut ρ0 γc
  imod saved_pred_alloc (GF := GF) (fun x : Data × Data => kbStageIC c g.γb x.1 x.2)
    DFrac.discard DFrac.valid_discard with ⟨%gic, #Hgic⟩
  imod saved_pred_alloc (GF := GF) Out0 DFrac.discard DFrac.valid_discard with ⟨%gout, #Hgout⟩
  imod dghostVar_alloc (GF := GF) false with ⟨%ρ1, Hl1⟩
  ihave Hl1 : srvLive ρ1 $$ [Hl1]; · iunfold srvLive; iexact Hl1
  imod ghostVar_alloc (GF := GF) (0 : Ino) with ⟨%γi0, Hi0pin⟩
  imod tokQ_alloc_cell L with ⟨%γo', Ho', Hbind1⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γc', Hcap', -⟩
  let Out1 : Data → IProp GF := pendingOut ρ1 γc'
  imod saved_pred_alloc (GF := GF) (fun x : Data × Data => kbStageIC c g.γb x.1 x.2)
    DFrac.discard DFrac.valid_discard with ⟨%gic', #Hgic'⟩
  imod saved_pred_alloc (GF := GF) Out1 DFrac.discard DFrac.valid_discard with ⟨%gout', #Hgout'⟩
  -- Allocate gate tokens for both opens (`γpre0, γcl0` for `ρ0`; `γpre1, γcl1` for `ρ1`)
  imod dghostVar_alloc (GF := GF) false with ⟨%γpre0, Hpre0⟩
  icases dghostVar_halves γpre0 false $$ Hpre0 with ⟨Hpre0a, Hpre0b⟩
  imod dghostVar_alloc (GF := GF) (none : GateRel) with ⟨%γcl0, Hcl0⟩
  icases dghostVar_halves γcl0 (none : GateRel) $$ Hcl0 with ⟨Hcl0a, Hcl0b⟩
  imod dghostVar_alloc (GF := GF) false with ⟨%γpre1, Hpre1Full⟩
  imod dghostVar_alloc (GF := GF) (none : GateRel) with ⟨%γcl1, Hcl1⟩
  icases dghostVar_halves γcl1 (none : GateRel) $$ Hcl1 with ⟨Hcl1a, Hcl1b⟩
  imodintro
  iframe Hnc
  let Rhk : IProp GF := iprop(dghostVar γpre0 DFrac.discard true ∗ dghostVar γpre1 DFrac.discard true)
  let Lk : TLink GF := crLink γr lw k0 γil
  let PrI : ApplyNames → GMap GoString backend.BktData → IProp GF := fun γA => srvPrI γr k0 γA.ph.ls
  let r0 : Option Nat := openTag r (uint.nat (metaIdx D0))
  let md0 : ApplyNames → ApplyPhys → BModeF HasLC.hasLC GF := fun γ0 π0 =>
    restartPendingMd c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half gic gout γo
  let G0 : ApplyNames → ApplyPhys → BNames → Data → IProp GF :=
    fun _ _ _ => restartPreGate (bootP (storage.openLimit cfg)) D0 γpre0
  let GJ : w64 → Data → ApplyNames → ApplyPhys → BNames → Data → IProp GF :=
    fun _ Dj _ _ _ => restartPreGate (bootP (storage.openLimit cfg)) Dj γpre1
  let TM0 : ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
    fun π γB P Ir' Q' => rtMeta γ.cl r0 π γB P iprop(Ir' ∗ batchWrites lw π.q π.m0.1) Q'
  let TM0h : ApplyNames → ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
    fun γA π γB P Ir' Q' mm =>
      iprop(rtMeta γ.cl r0 π γB P Ir' Q' mm ∗ heldAt γA (batchWrites lw π.q π.m0.1) (savedWrites lw π.q π.m0.1) mm.1)
  let TMJ : w64 → ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
    fun j π γB P Ir' Q' => rtMeta γ.cl (some (uint.nat j)) π γB P iprop(Ir' ∗ batchWrites lw π.q π.m0.1) Q'
  let TMJh : w64 → ApplyNames → ApplyPhys → BNames → BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF :=
    fun j γA π γB P Ir' Q' mm =>
      iprop(rtMeta γ.cl (some (uint.nat j)) π γB P Ir' Q' mm ∗
        heldAt γA (batchWrites lw π.q π.m0.1) (savedWrites lw π.q π.m0.1) mm.1)
  let ExOut0 : ApplyNames → ApplyPhys → GName → BNames → IProp GF :=
    fun γA π0 gx γB => restartOpenGateInv γr' γA π0 γB (bootP (storage.openLimit cfg)) gx ρ0 γpre0 γcl0 lw D0 A0
  let ExOutJ : w64 → Data → ApplyNames → ApplyPhys → GName → BNames → IProp GF :=
    fun _ Dj γA πJ gx γB => iprop(∃ A1 : List EntryModel, ⌜uint.nat (metaIdx Dj) = A1.length⌝ ∗
      srvRLogLb γr'.raft A1 ∗
      restartOpenGateInv γr' γA πJ γB (bootP (storage.openLimit cfg)) gx ρ1 γpre1 γcl1 lw Dj A1)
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
      dghostVar γ0.bt (DFrac.own (1 : Qp).half) false -∗
      ghostVar π0.mt (1 : Qp).half.half π0.m0.1 -∗
      ∀ (P : BParams) (W Pk : BNames → IProp GF),
        newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D0 (Qu0 γ0 π0) (Qc0 γ0 π0) P W Pk (md0 γ0 π0))
      $$ [Hv Hpc Hl0 Ho HlcO Hcap]
  · iintro Hpre HlcO1 %γ0 %π0 #Hinv0 Hcu0 Hwr0 Hbt0 Hmt0
    have hQu : ∀ y : Option (Nat × Nat × Ino) × Ino,
        ghostVar (GF := GF) g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ0)) ∗
        ghostVar g.γpv (1 : Qp).half (r, some D0) ∗
        ghostVar γ0.cur (1 : Qp).half γ0.ph ∗
        ((∃ d, Qtriv d ()) ∨ ⌜true = true ∧ (some D0 : Option Data) ≠ none⌝) ⊢ Qu0 γ0 π0 y := by
      intro _
      iintro ⟨Hv, Hp, Hcu, -⟩
      dsimp only [Qu0]; iframe Hv Hcu Hp
    ihave Hupd := bornOpenGlue_selRt cfg c img eqD L g γd γf (WLb L γf) js hs r (some D0) D0
      γo γc ρ0 gic gout γ0 π0 Lk true Qtriv (Or.inl rfl) (Qu0 γ0 π0) (fun y => hQu y)
      $$ Hs Hinv0 Hv Hpc Hcu0 Hl0 Hwr0 Hbt0 Hmt0 Ho [HlcO HlcO1] Hcap [] []
    · iapply (lc_split (n := 3) (m := 1)).2; iframe HlcO HlcO1
    · iintro !> %hn; cases hn
    · iunfold bornClient; iright; isplitr; · ipureintro; exact ⟨rfl, by simp⟩
      iintro !>; iexact HclB
    ihave Hn0 := existHalfPre_openU cfg js hs (fun _ => iprop(True)) hfile $$ [Hpre]
    · isplitl [Hpre]; · iexact Hpre
      imodintro; itrivial
    ihave #Hlaws := writer_restartPending_laws c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half
    icases Hlaws with ⟨#Hst, #Hsy⟩
    dsimp only [md0, restartPendingMd]
    iapply dataOpen0KC cfg js hs D0 (restartPendingKB c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half) (fun _ _ => inferInstance)
      (kbStageIC c g.γb) Out0 gic gout γo (gqOf γo) (config.snapDirOf cfg.DataDir') hnf rfl
      (fun _ => iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ0)) ∗
        ghostVar γ0.cur (1 : Qp).half γ0.ph ∗ ghostVar g.γpv (1 : Qp).half (r, some D0)))
      (Qu0 γ0 π0) (Qc0 γ0 π0) (fun _ => .rfl)
      (fun y => by dsimp only [Qc0]; iintro ⟨⟨Hv, Hcu, Hp⟩, Hn⟩; iframe Hv Hcu Hp Hn)
      (fun _ => iprop(True))
    iframe Hn0 Hgic Hgout Hupd
    isplitr; · iExactEq Hst; rfl
    iExactEq Hsy; rfl
  ihave #Hds0 : dsRt γ.cl r0 D0 $$ []
  · ihave #Hc0 := Hcert0
    iunfold dbCertS at Hc0
    icases Hc0 with ⟨-, -, #Hds⟩
    rw [← hγcl]
    iapply openTag_seed c.cl r D0 $$ Hds
  ihave #HRpre0 : □ (□ Rhk -∗ dghostVar γpre0 DFrac.discard true) $$ []
  · iintro !> #⟨#H0, -⟩; iexact H0
  ihave #HRpre1 : □ (□ Rhk -∗ dghostVar γpre1 DFrac.discard true) $$ []
  · iintro !> #⟨-, #H1⟩; iexact H1
  ihave #HLb0' : srvRLogLb γr'.raft A0 $$ []
  · iapply srvRLogLb_congr_cl γ γr'.raft.raft rfl A0 $$ HLb0
  ihave Hlaw0' := restartGate_bootOpenLawRPTMGH c γc g.γb ρ0 r gic gout γo cfg
    γr' k0 lw γil Ir (fun _ _ => iprop(True)) Rhk γpre0 γcl0 D0 A0 hQtrue hlim hfacts hLen0 hD0clmP hSt0
    $$ [$HclB $Hcert0 $HLb0' $Hsrl' $Hkv' $HRpre0 $Hpre0a $Hcl0a $Hlw1]
  have eLaw0 : bootOpenLawRPTMGH Rhk c.cl (fun gBoot γA => ciSaved gBoot c.cl γA) G0
      (fun π γB P Ir' Q' => rtMeta c.cl r0 π γB P iprop(Ir' ∗ batchWrites lw π.q π.m0.1) Q')
      (fun γA π γB P Ir' Q' mm => iprop(rtMeta c.cl r0 π γB P Ir' Q' mm ∗
        heldAt γA (batchWrites lw π.q π.m0.1) (savedWrites lw π.q π.m0.1) mm.1))
      (bootP (storage.openLimit cfg)) md0 D0 (crLink γr' lw k0 γil) Ir (fun _ _ => iprop(True))
      (fun γA => srvPrI (GF := GF) γr' k0 γA.ph.ls)
      (fun Hk => ∀ γB, srvHkRowPropIG (GF := GF) (bootP (storage.openLimit cfg)) γr' k0 (metaIdx D0) γpre0 (Hk γB))
      ExOut0 ⊢
    bootOpenLawRPTMGH Rhk γ.cl (fun gBoot γA => ciSaved gBoot γ.cl γA) G0 TM0 TM0h
      (bootP (storage.openLimit cfg)) md0 D0 Lk Ir (fun _ _ => iprop(True)) PrI
      (fun Hk => ∀ γB, srvHkRowPropIG (GF := GF) (bootP (storage.openLimit cfg)) γr k0 (metaIdx D0) γpre0 (Hk γB))
      ExOut0 := by
    change _ ⊢ _; rw [show c.cl = γ.cl from hγcl]; exact BIBase.Entails.rfl
  ihave HbaseLaw := eLaw0 $$ Hlaw0'
  let ExIn := fun γA π gx γB => iprop(ExOut0 γA π gx γB ∗ srvRaftLogInv γr.raft)
  ihave Hlaw0 : bootOpenLawRPTMGH Rhk γ.cl (fun gBoot γA => ciSaved gBoot γ.cl γA) G0 TM0 TM0h
      (bootP (storage.openLimit cfg)) md0 D0 Lk Ir (fun _ _ => iprop(True)) PrI
      (fun Hk => ∀ γB, srvHkRowPropIG (GF := GF) (bootP (storage.openLimit cfg)) γr k0 (metaIdx D0) γpre0 (Hk γB))
      ExIn $$ [HbaseLaw]
  · iunfold bootOpenLawRPTMGH
    iunfold bootOpenLawRPTMGH at HbaseLaw
    iintro %gb %ga %π %gx %bh %ci %lg Hm Hsp Hbp Hsch Hcp Hbh Hci Ht Hi
    imod HbaseLaw $$ %gb %ga %π %gx %bh %ci %lg Hm Hsp Hbp Hsch Hcp Hbh Hci Ht Hi
      with ⟨%Hk, %hok, Hhooks, Hmake, Hseed⟩
    imodintro
    iexists Hk
    isplitr
    · ipureintro; exact hok
    iframe Hhooks Hseed
    iintro %i0 %γB Hq
    imod Hmake $$ %i0 %γB Hq with ⟨Hq, Hic, HG, Hex⟩
    imodintro
    unfold ExIn
    iframe Hq Hic HG Hex
    iExactEq Hsrl; rfl
  -- Only a multi-voter cluster needs the original record.
  let eligible := ∃ id, γ.vs = [id]
  letI : Decidable eligible := Classical.propDecidable eligible
  let ExAfter := fun γA π gx γB => iprop(ExOut0 γA π gx γB ∗
    (if eligible then
      snapshotAtOpen {bootKB γB null gx (storage.openLimit cfg) with cm := true}
        (batchLockInv (γA.withPh (futPhys π γB))
          (TM0 (futPhys π γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (fun _ => iprop(True))))
        (srvPrI γr k0 π.ls)
    else srvRaftLogInv γr.raft))
  have hOpen : bootstrapBackend.firstOpen (bootP (storage.openLimit cfg)) D0 (metaIdx D0, metaTermOf D0)
      G0 TM0 TM0h Ir (fun _ _ => iprop(True)) PrI md0 ExIn ExAfter := by
    by_cases he : eligible
    · simp only [ExAfter, ite_eq_left he]
      obtain ⟨id, hv⟩ := he
      exact firstOpen_snapshot _ D0 (metaIdx D0, metaTermOf D0) id γr k0 hPin.1 hv
        G0 TM0 TM0h Ir (fun _ _ => iprop(True)) c γc g.γb ρ0 r (1 : Qp).half.half gic gout γo ExOut0
    simp only [ExAfter, ite_eq_right he]
    exact bootstrapBackend.firstOpen_same _ _ _ _ _ _ _ _ _ _ ExIn
  let bmJ : w64 → Data → ApplyNames → ApplyPhys → Fs.Ino → BModeF HasLC.hasLC GF := fun j _ γA πJ _ =>
    restartPendingMd c γc' g.γb ρ1 (some (uint.nat j)) γA πJ (1 : Qp).half.half gic' gout' γo'
  let ExInJ := fun j Dj γA π gx γB => iprop(ExOutJ j Dj γA π gx γB ∗ srvRaftLogInv γr.raft)
  let ExAfterJ := fun j Dj γA π gx γB => iprop(ExOutJ j Dj γA π gx γB ∗
    (if eligible then
      snapshotAtOpen {bootKB γB null gx (storage.openLimit cfg) with cm := true}
        (batchLockInv (γA.withPh (futPhys π γB))
          (TMJ j (futPhys π γB) γB (bootP (storage.openLimit cfg)) (Ir γB) (fun _ => iprop(True))))
        (srvPrI γr k0 π.ls)
    else srvRaftLogInv γr.raft))
  have hOpenJ : ∀ j Dj is, bootstrapBackend.firstOpen (bootP (storage.openLimit cfg)) Dj (j, metaTermOf Dj)
      (GJ j Dj) (TMJ j) (TMJh j) Ir (fun _ _ => iprop(True)) PrI
      (fun ga π => bmJ j Dj ga π is) (ExInJ j Dj) (ExAfterJ j Dj) := by
    intro j Dj is
    by_cases he : eligible
    · simp only [ExAfterJ, ite_eq_left he]
      obtain ⟨id, hv⟩ := he
      exact firstOpen_snapshot _ Dj (j, metaTermOf Dj) id γr k0 hPin.1 hv
        (GJ j Dj) (TMJ j) (TMJh j) Ir (fun _ _ => iprop(True)) c γc' g.γb ρ1 (some (uint.nat j))
        (1 : Qp).half.half gic' gout' γo' (ExOutJ j Dj)
    simp only [ExAfterJ, ite_eq_right he]
    exact bootstrapBackend.firstOpen_same _ _ _ _ _ _ _ _ _ _ (ExInJ j Dj)
  let QuJ : w64 → ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun j γA _ y =>
    iprop(⌜y.1 = none⌝ ∗
      ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1)) ∗
      (ghostVar γA.cur (1 : Qp).half.half.half γA.ph ∗
      ghostVar γA.cur (1 : Qp).half.half γA.ph ∗
      monoNatLbOwn γf (uint.nat j) ∗ srvRetired ρ0) ∗
      onFs (iprop(∃ h : NamesH, ⌜h.cur !! go!"db" = some (.file y.2)⌝ ∗
        osNames (L := atCtxD L) js (.only [go!"db"]) (.own Qp.quarter) h)))
  let QcJ : w64 → ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun j γA _ y =>
    iprop(ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1)) ∗
      ghostVar γA.cur (1 : Qp).half.half.half γA.ph ∗
      ghostVar γA.cur (1 : Qp).half.half γA.ph ∗
      monoNatLbOwn γf (uint.nat j) ∗
      srvRetired ρ0 ∗
      snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb L γf)) ∗
      □ WLb L γf (uint.nat j) ∗
      (∃ J' : Fs.Ino, onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare y.2 J')))
  let QcJOut : w64 → ApplyNames → ApplyPhys → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun j _ _ y =>
    iprop(ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1)) ∗
      monoNatLbOwn γf (uint.nat j) ∗
      srvRetired ρ0 ∗
      snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb L γf)) ∗
      □ WLb L γf (uint.nat j) ∗
      (∃ J' : Fs.Ino, onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare y.2 J')))
  let QrJ : w64 → Data → Fs.Ino → IProp GF := fun j _ _ =>
    iprop(∃ i0' : Ino, ghostVar γi0 (1 : Qp).half i0' ∗
      ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none (uint.nat (metaIdx D0)) (γo, i0', r, γc) true (some ρ0)) ∗
      bornInstallReceipt c L γd j)
  let RecPost : w64 → Data → IProp GF := fun j Dj =>
    iprop(tmpCell (atCtxD L) (config.snapDirOf c.dd) ∗ dbCertS c.γ (some (uint.nat j)) Dj ∗
      dghostVar γpre0 DFrac.discard true ∗
      dghostVar γpre1 (DFrac.own (1 : Qp).half) false ∗
      dghostVar γcl1 (DFrac.own (1 : Qp).half) (none : GateRel) ∗
      ∃ (γ0 : ApplyNames) (π0 : ApplyPhys) (gx0 : GName) (γo : BNames),
        restartOpenGateInv γr' γ0 π0 γo (bootP (storage.openLimit cfg)) gx0 ρ0 γpre0 γcl0 lw D0 A0 ∗
        dghostVar γcl0 (DFrac.own (1 : Qp).half) (none : GateRel))
  let Rk : IProp GF := iprop(£ 1 ∗ £ 1 ∗ £ 1 ∗ £ 1)
  let Kp : IProp GF := iprop(srvLive ρ1 ∗ ghostVar γi0 1 (0 : Ino) ∗ tokQ γo' ∗ monoNatAuthOwn γc' 1 0 ∗ £ 1 ∗
    dghostVar γpre0 (DFrac.own (1 : Qp).half) false ∗ dghostVar γcl0 (DFrac.own (1 : Qp).half) (none : GateRel) ∗
    dghostVar γpre1 (DFrac.own 1) false ∗ dghostVar γcl1 (DFrac.own (1 : Qp).half) (none : GateRel) ∗
    dghostVar γcl1 (DFrac.own (1 : Qp).half) (none : GateRel) ∗
    dghostVar lw (DFrac.own (1 : Qp).half.half.half) (none : Option SrvLate))
  have hG0Cr : ∀ (γ0 : ApplyNames) (π0 : ApplyPhys) (γB : BNames),
      ⊢ iprop(□ ∀ st : BSess, G0 γ0 π0 γB st.S -∗ G0 γ0 π0 γB (st.create mvcc.metaBI).S) := by
    intro _ _ _
    iintro !> %st Hg
    iunfold G0 at Hg; iunfold G0
    iunfold restartPreGate at Hg; iunfold restartPreGate
    icases Hg with (%heq | #Hrel)
    · ileft; ipureintro
      refine ⟨?_, ?_, ?_⟩
      · have hHB : (bootP (storage.openLimit cfg)).HB mvcc.metaBI.name = true := hbpP.2.2.1 mvcc.metaBI.name |> fun h => by
          rw [h]; decide
        have hs1 : sData (bootP (storage.openLimit cfg)) (st.create mvcc.metaBI).S =
            sData (bootP (storage.openLimit cfg)) st.S := by
          apply GMap.ext_iff'.2; intro nk
          rw [sData_lookupD, sData_lookupD]
          by_cases hn : nk.1 = mvcc.metaBI.name
          · rw [hn, hHB]; simp
          · simp only [BSess.create, dget]
            cases hlu : st.S.lookup mvcc.metaBI.name with
            | none => simp only [↓reduceIte, GMap.lookup_insert_ne _ _ (Ne.symm hn)]
            | some _ => simp only [reduceCtorEq, ↓reduceIte]
        exact hs1.trans heq.1
      · unfold fkVals
        have hd : ∀ k, dget (st.create mvcc.metaBI).S go_etcd_io.etcd.server.v3.storage.schema.metaName k =
            dget st.S go_etcd_io.etcd.server.v3.storage.schema.metaName k := by
          intro k; simp only [BSess.create, dget]
          cases hlu : st.S.lookup mvcc.metaBI.name with
          | none =>
            have hlu' : st.S.lookup go_etcd_io.etcd.server.v3.storage.schema.metaName = none := hlu
            simp only [↓reduceIte, show mvcc.metaBI.name = go_etcd_io.etcd.server.v3.storage.schema.metaName from rfl,
              GMap.lookup_insert, hlu', Option.bind_some, Option.bind_none, GMap.lookup_empty]
          | some _ => simp only [reduceCtorEq, ↓reduceIte]
        change (dget (st.create mvcc.metaBI).S go_etcd_io.etcd.server.v3.storage.schema.metaName _,
            dget (st.create mvcc.metaBI).S go_etcd_io.etcd.server.v3.storage.schema.metaName _) = _
        rw [hd, hd]; exact heq.2.1
      · have hd : dget (st.create mvcc.metaBI).S go_etcd_io.etcd.server.v3.storage.schema.metaName
            go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes =
          dget st.S go_etcd_io.etcd.server.v3.storage.schema.metaName
            go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes := by
          simp only [BSess.create, dget]
          cases hlu : st.S.lookup mvcc.metaBI.name with
          | none =>
            have hlu' : st.S.lookup go_etcd_io.etcd.server.v3.storage.schema.metaName = none := hlu
            simp only [↓reduceIte, show mvcc.metaBI.name = go_etcd_io.etcd.server.v3.storage.schema.metaName from rfl,
              GMap.lookup_insert, hlu', Option.bind_some, Option.bind_none, GMap.lookup_empty]
          | some _ => simp only [reduceCtorEq, ↓reduceIte]
        rw [hd]; exact heq.2.2
    · iright; iexact Hrel
  have hS := hSpecVseTMGH γw γd γf N γ.cl lw Rhk D0 (metaIdx D0, metaTermOf D0) Rk Lk Ir
    (fun _ _ => iprop(True)) G0 GJ TM0 TM0h TMJ TMJh ExAfter ExAfterJ PrI
    (fun Hk => ∀ γB, srvHkRowPropIG (GF := GF) (bootP (storage.openLimit cfg)) γr k0 (metaIdx D0) γpre0 (Hk γB))
    (bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs)
    md0 Qu0 Qc0 QcS Qc0Out QcSOut Qs Kp ((some D0 : Option Data) ≠ none)
    srvRowShare (some (1 : Qp).half)
    bmJ QuJ QcJ QcJOut QrJ PrI
    (fun j Hk => ∀ γB, srvHkRowPropIG (GF := GF) (bootP (storage.openLimit cfg)) γr k0 j γpre1 (Hk γB))
    RecPost ExIn ExInJ hOpen hOpenJ
    hlen hwne hcfg.1 hwb trivial (by unfold fracRest srvRowShare; exact Qp.half_add_half 1)
    (fun γA' π γB P Ir' Q' m => rtMeta_held_to_bw γ.cl r0 lw γA' π γB P Ir' Q' m)
    (fun j γA' π γB P Ir' Q' m => rtMeta_held_to_bw γ.cl (some (uint.nat j)) lw γA' π γB P Ir' Q' m)
    hG0Cr
    (fun π γB P Ir' Q' mm D0' hP' => rtMeta_bw_hkData_metaIs γ.cl r0 lw π γB P Ir' Q' mm D0' hP')
    (bornExistHalf_trueR hEx cfg js hs D0 hname)
  iapply wp_ncfupd_post _ _ rfl
  wp_apply hS $$ [Hfg HFx HnewF Hlaw0 Hcw HLB Hlc1 HlcPin Hlc2 Hlc3 Hl1 Hi0pin Ho' Hcap' Hlc4 Hpre0b Hcl0b Hpre1Full Hcl1a Hcl1b Hlw2] as %bkl %err Hr
  · iframe Hfg HFx HnewF Hlaw0 Hcw HsdAt HLB Hz Hvoff Htp
    isplitr; · ipureintro; exact ⟨hm0, hClm0.2⟩
    isplitr
    · iintro !> %γ0 %π0 %W ⟨%hm', %hr', %hrs'⟩ Hbw
      iapply snap_createR_rt_bw γ.cl r0 lw γ0 π0 (bootP (storage.openLimit cfg)) D0 W hm' hr' hciP hrs' Lk Ir
        (fun _ _ => iprop(True)) (fun γB => PrI (γ0.withPh (futPhys π0 γB))) $$ [$Hds0 $Hbw]
    isplitr
    · iintro %γ0 %π0
      ihave Hsf := bornRestart_syncFrames_selRt cfg c γc g.γb ρ0 r γ0 π0 (1 : Qp).half.half gic gout γo js
        iprop(ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0) (some ρ0)) ∗
          ghostVar γ0.cur (1 : Qp).half γ0.ph ∗ ghostVar g.γpv (1 : Qp).half (r, some D0)) ⟨cf, hcf⟩
      isimp only [bootSyncLaw, md0, restartPendingMd, hcf] at Hsf
      dsimp only [bootSyncLaw, md0, restartPendingMd]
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
        iapply bornROpen_swap0_rtH c img eqD L g γd γf (WLb L γf) js γo γc ρ0 gic gout r (some D0) γ0 π0 Lk
          ⟨W64 0, W64 0, W64 0, false⟩ (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB' => batchLockInv (γ0.withPh (futPhys π0 γB'))
            (TM0 (futPhys π0 γB') γB' (bootP (storage.openLimit cfg)) (Ir γB') (fun _ => iprop(True))))
          (fun γB' => batchLockInv (γ0.withPh (futPhys π0 γB'))
            (TM0h (γ0.withPh (futPhys π0 γB')) (futPhys π0 γB') γB' (bootP (storage.openLimit cfg)) (Ir γB') (fun _ => iprop(True))))
          cfg.UnsafeNoFsync'
          (fun y => iprop(ghostVar g.γpv (1 : Qp).half (r, some D0) ∗
            onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 js)))
          io (fun γB' => PrI (γ0.withPh (futPhys π0 γB'))) Hk0 $$ Hs Hinv0 Hout Hs0
      · simp only [↓reduceIte]
        iapply bornROpen_swap0_rtH c img eqD L g γd γf (WLb L γf) js γo γc ρ0 gic gout r (some D0) γ0 π0 Lk
          ⟨W64 0, W64 0, W64 0, false⟩ (config.backendPathOf cfg.DataDir') γB (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gx)
          (fun γB' => batchLockInv (γ0.withPh (futPhys π0 γB'))
            (TM0 (futPhys π0 γB') γB' (bootP (storage.openLimit cfg)) (Ir γB') (fun _ => iprop(True))))
          (fun γB' => batchLockInv (γ0.withPh (futPhys π0 γB'))
            (TM0h (γ0.withPh (futPhys π0 γB')) (futPhys π0 γB') γB' (bootP (storage.openLimit cfg)) (Ir γB') (fun _ => iprop(True))))
          cfg.UnsafeNoFsync'
          (fun y => iprop(ghostVar g.γpv (1 : Qp).half (r, some D0) ∗
            onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 js)))
          io (fun γB' => PrI (γ0.withPh (futPhys π0 γB'))) Hk0 $$ Hs Hinv0 Hout Hs0
    isplitl [Hl1 Hi0pin Ho' Hcap' Hlc4 Hpre0b Hcl0b Hpre1Full Hcl1a Hcl1b Hlw2]
    · dsimp only [Kp]; iframe Hl1 Hi0pin Ho' Hcap' Hlc4 Hpre0b Hcl0b Hpre1Full Hcl1a Hcl1b Hlw2
    isplitr
    · icases Hpair0 with (%h0 | #Hc)
      · ileft; ipureintro; exact h0
      · iright; iintro !>; iexact Hc
    isplitl [Hlc1 HlcPin Hlc2 Hlc3]; · dsimp only [Rk]; iframe Hlc1 HlcPin Hlc2 Hlc3
    isplitr
    · -- Uniform recovery wand (`uint.Z (metaIdx D0) < uint.Z p.1`, releasing `G0` via `beginClose`!)
      iintro %p %i0 %γoB %gx0 %γ0 %π0 %Hk0 ⟨%hlt, -, %hπ0m⟩ #HinvA Htk #Hpp
        ⟨Hlc1, HlcPin, Hlc2, Hlc3⟩ ⟨Hl1, Hi0pin, Ho', Hcap', Hlc4, Hpre0b, Hcl0b, Hpre1Full, Hcl1a, Hcl1b, Hlw2⟩
        ⟨#Hgate0, -⟩ HnV HnFk HnCk Hout Hlc5 Hnc
      let γA := γ0.withPh (futPhys π0 γoB)
      -- Split `HnCk` into two 1/4 shares and run `restartOpenGateInv_beginClose` to release `G0` for `bo.Close()`!
      have hckSp := dghostVar_split (GF := GF) (futPhys π0 γoB).ck (claimOfP (bootP (storage.openLimit cfg)) D0)
        (DFrac.own (1 : Qp).half.half) (DFrac.own (1 : Qp).half.half)
      rw [DFrac.op_own, Qp.half_add_half] at hckSp
      icases hckSp $$ HnCk with ⟨HnCk1, -⟩
      have hv0 : vData (bootP (storage.openLimit cfg)) (D0, ⟨∅, W64 0⟩) =
          sData (bootP (storage.openLimit cfg)) D0 :=
        vData_reset (bootP (storage.openLimit cfg)) D0 ⟨∅, W64 0⟩
      isimp only [hv0] at HnV
      imod restartOpenGateInv_beginClose γr' γ0 π0 γoB (bootP (storage.openLimit cfg)) gx0 ρ0 γpre0 γcl0 lw D0 A0
          ⊤ (CoPset.subseteq_top) $$ [$Hgate0 $Hpre0b $Hcl0b $HnV $HnFk $HnCk1] with ⟨#Hpre0Disc, Hcl0b⟩
      icases dghostVar_halves γpre1 false $$ Hpre1Full with ⟨Hpre1a, Hpre1b⟩
      isimp only [storage.openOutMH, md0, restartPendingMd] at Hout
      icases Hout with ⟨#Hci, ⟨%oc, Hv, Hpc, Hname⟩, -, HinoP, #Htag⟩
      iunfold cmtInvKcH at Hci
      icases Hci with ⟨-, -, -, -, -, -, #Hlast0⟩
      have hltN : uint.nat (metaIdx D0) < uint.nat p.1 := by
        dsimp only at hlt; have := uint_nat_eq (metaIdx D0); have := uint_nat_eq p.1; omega
      have hp_ne : p.1 ≠ W64 0 := by intro h0; rw [h0] at hltN; simp at hltN
      imod bornRestartTake_sel_ticket c img eqD L g γd γf (WLb L γf) js i0 γo γc ρ0 r D0
          (config.snapDirOf cfg.DataDir') htrans p.1 hltN
        $$ Hs HclB Hv Hpc [Hname] Htk Hlc1 HlcPin Hlc2 Hlc3 Hnc
        with ⟨Hnc, Htmp, Hname, -, #HdirJ, %Dj, %js', %isrc, Hv, #Hip, #Hlit, #HimgJ, #HsvJ, Hheld⟩
      · iExactEq Hname; rfl
      ihave Hbp := dataBPathQU γoB.db (config.backendPathOf cfg.DataDir') i0 js $$ [Hname HinoP]
      · iframe HinoP; iExactEq Hname; rfl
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
      have hmiJ : metaIdx Dj = p.1 := metaIdx_of_metaIs hmJ.1
      have hidxJ : uint.nat p.1 = uint.nat (metaIdx Dj) := by rw [hmiJ]
      ihave #HcertJ := bornInstall_certificate c p.1 Dj hidxJ $$ [$HsrvJ $HconfJ]
      imod dbCertS_restartImgFacts c.γ γ ρo hγcl hγboot hγmt hPin (some (uint.nat p.1)) Dj $$ Hsrl Hkv HcertJ
        with ⟨-, %AJ, %uJ, %hImgJ, #HLbJ, -, -, -⟩
      obtain ⟨-, -, hLenJ, -, hStJ, hClmJ, -, -, -, -, -⟩ := hImgJ
      have hDjclmP : claimOfP (bootP (storage.openLimit cfg)) Dj = kvClaim γr'.kv AJ := by
        unfold claimOfP; simp only [hkData_lookup, hclaimP, ↓reduceIte]; exact hClmJ.1
      ihave #HdsJ : dsRt γ.cl (some (uint.nat p.1)) Dj $$ []
      · ihave #HcJ := HcertJ
        iunfold dbCertS at HcJ
        icases HcJ with ⟨-, -, #Hd⟩
        rw [← hγcl]; iexact Hd
      ihave #HwlJ : □ WLb L γf (uint.nat p.1) $$ []
      · iintro !>; iapply HwlPost $$ %p Hpp
      imod mono_nat_own_update (GF := GF) (γ := γc') (uint.nat (metaIdx Dj)) (Nat.zero_le _) $$ Hcap'
        with ⟨Hcap', #HcapLb'⟩
      have htagJ : openTag (some (uint.nat p.1)) (uint.nat (metaIdx Dj)) = some (uint.nat p.1) := by
        unfold openTag; rw [hmiJ, ite_eq_left ⟨rfl, by omega⟩]
      ihave #HLbJ' : srvRLogLb γr'.raft AJ $$ []
      · iapply srvRLogLb_congr_cl γ γr'.raft.raft rfl AJ $$ HLbJ
      ihave HlawJ' := restartGate_bootOpenLawRFPTMGH c γc' g.γb ρ1 (some (uint.nat p.1))
        gic' gout' γo' cfg γr' k0 lw γil Ir (fun _ _ => iprop(True)) Rhk γpre1 γcl1 Dj AJ
        hQtrue hlim hfacts hLenJ hDjclmP hStJ
        $$ [$HclB $HcertJ $HLbJ' $Hsrl' $Hkv' $HRpre1 $Hpre1a $Hcl1a $Hlw2]
      ihave HlawJ : bootOpenLawRFPTMGH Rhk γ.cl (fun gBoot γA => ciSaved gBoot γ.cl γA) (GJ p.1 Dj) (TMJ p.1) (TMJh p.1)
          (bootP (storage.openLimit cfg)) (bmJ p.1 Dj) Dj Lk Ir (fun _ _ => iprop(True)) PrI
          (fun Hk => ∀ γB, srvHkRowPropIG (GF := GF) (bootP (storage.openLimit cfg)) γr k0 p.1 γpre1 (Hk γB))
          (ExInJ p.1 Dj) $$ [HlawJ']
      · have hclEq : c.cl = γ.cl := hγcl
        iunfold bootOpenLawRFPTMGH at HlawJ'
        iunfold bootOpenLawRFPTMGH
        iintro %gBoot %γA' %πJ' %gx' %bh %ci %lgh %hm' #H1 #H2 #H3 #H4 #H5 #H6 #H7 #H8
        imod HlawJ' $$ %gBoot %γA' %πJ' %gx' %bh %ci %lgh %hm' H1 H2 H3 H4 H5 [H6] [H7] [H8]
          with ⟨%Hk, %hHk, #Hhooks, Hcert, #Hseed⟩
        · rw [hclEq]; iexact H6
        · rw [hclEq]; iexact H7
        · iExactEq H8; rfl
        imodintro; iexists Hk
        isplitr; · ipureintro; rw [← hmiJ]; exact hHk
        isplitr
        · iExactEq Hhooks; dsimp only [TMJ, TMJh, PrI]; rw [hclEq, htagJ]; rfl
        isplitl [Hcert]
        · iintro %is %i0' %γB' Hq
          imod Hcert $$ %is %i0' %γB' Hq with ⟨Hq, Hic, HG, HEx⟩
          imodintro; iframe Hq HG
          isplitl [Hic]
          · iExactEq Hic; dsimp only [TMJ, TMJh, PrI]; rw [hclEq, htagJ]; rfl
          unfold ExInJ
          isplitl [HEx]
          rotate_left
          · iExactEq Hsrl; rfl
          dsimp only [ExOutJ]; iexists AJ; iframe HLbJ' HEx; ipureintro; exact hLenJ
        · imodintro; iExactEq Hseed; rfl
      isimp only [hdd] at Hheld
      ihave Hheld' := storage.snapHeldQ_frame (snap.snapDBPath (config.snapDirOf cfg.DataDir') p.1)
          (1 : Qp).half js' (fun i' => iprop(⌜i' = isrc⌝)) (RecPost p.1 Dj)
        $$ [Htmp Hheld Hpre1b Hcl1b Hcl0b]
      · dsimp only [RecPost]
        iframe Htmp Hheld HcertJ Hpre0Disc Hpre1b Hcl1b
        iexists γ0, π0, gx0, γoB; iframe Hgate0 Hcl0b
      imodintro
      iframe Hnc Hpp
      iexists Dj, (1 : Qp).half, some (1 : Qp).half, js', (fun i' => iprop(⌜i' = isrc⌝))
      iframe Hheld'
      isplitr
      · ipureintro; exact ⟨by unfold fracRest; exact Qp.half_add_half 1, hso⟩
      isplitr
      · -- Release `G0` on the old backend for `bo.Close()`!
        iintro !> %_; iunfold G0; iunfold restartPreGate; iright; iexact Hpre0Disc
      isplitr; · ipureintro; exact hmJ
      isplitr; · rw [← hγcl]; iexact HciJ
      isplitr; · iexact HIr
      isplitr; · iintro %_; itrivial
      iintro %πJ ⟨%hπm, %hπrk, -, %hπrs⟩ HwrJ HbtJ HmtJ Hcu8 Hnc
      imod ghostVar_update i0 $$ Hi0pin with Hi0pin
      icases ghostVar_halves γi0 i0 $$ Hi0pin with ⟨Hi0a, Hi0b⟩
      ihave #Hlast0A : cmtInvLastR γoB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx0)
          (batchLockInv (γ0.withPh (futPhys π0 γoB))
            (TM0 (futPhys π0 γoB) γoB (bootP (storage.openLimit cfg)) (Ir γoB) (fun _ => iprop(True))))
          (batchLockInv (γ0.withPh (futPhys π0 γoB))
            (TM0h (γ0.withPh (futPhys π0 γoB)) (futPhys π0 γoB) γoB (bootP (storage.openLimit cfg)) (Ir γoB) (fun _ => iprop(True))))
          (PrI γA) (restartPendingKB c γc g.γb ρ0 r γA γA.ph (1 : Qp).half.half) γo (Hk0 γoB) $$ []
      · iExactEq Hlast0; rfl
      imod bornRestartRec_bundle_selRt c img eqD L cfg g γd γf (WLb L γf) (hWlbMono γf) hdd hnf hImgEq
          γA πJ Lk γo γc ρ0 r i0 js js' isrc (uint.nat (metaIdx D0))
          γoB (bootP (storage.openLimit cfg)) (mvcc.api.mvccW gx0)
          (batchLockInv (γ0.withPh (futPhys π0 γoB))
            (TM0 (futPhys π0 γoB) γoB (bootP (storage.openLimit cfg)) (Ir γoB) (fun _ => iprop(True))))
          (batchLockInv (γ0.withPh (futPhys π0 γoB))
            (TM0h (γ0.withPh (futPhys π0 γoB)) (futPhys π0 γoB) γoB (bootP (storage.openLimit cfg)) (Ir γoB) (fun _ => iprop(True))))
          (PrI γA) (Hk0 γoB)
          γo' γc' ρ1 gic' gout' p.1 Dj hliveJ hltN hg
        $$ Hs HclB HinvA Hcu8 Hl1 HwrJ HbtJ HmtJ Hv Hmem Hlast0A Hbp Hip Hlit HimgJ HsvJ HcertJ HdirJ HwlJ Hfz
          Ho' Hcap' HcapLb' Hgic' Hgout' Hlc4 Hlc5 with HbkRec
      imodintro
      iframe Hnc HlawJ
      isplitr
      · iintro %W HbwJ
        iapply snap_createR_rt_bw γ.cl (some (uint.nat p.1)) lw γA πJ (bootP (storage.openLimit cfg)) Dj W
          (by rw [hπm]; exact hmJ.1) hπrk.symm hciP hπrs Lk Ir (fun _ _ => iprop(True))
          (fun γB' => PrI (γA.withPh (futPhys πJ γB'))) $$ [$HdsJ $HbwJ]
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
          isimp only [md0, restartPendingMd, BModeF.at, BMode.tagOf] at Hrc
          ihave Hr := Hren0 $$ %D0' Hrc Hcl Hst
          iunfold renStep at Hr
          iunfold renStep
          icases Hr with (%hn | Hr)
          · ileft; ipureintro; exact hn
          iright
          isimp only [onFs_eq] at Hr
          isimp only [onFs_eq]
          iintro %R1 %d1 %bs %bt %i1 %old %h1 %hd1 %l1 %l2 %hp Hsrc Hdst HF
          ihave Hau := Hr $$ %R1 %d1 %bs %bt %i1 %old %h1 %hd1 %l1 %l2 %hp Hsrc Hdst HF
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
        iapply bornRun_swap1_rtH c img eqD L g γd γf (WLb L γf) (uint.nat p.1) γo' γc' ρ1 gic' gout'
          (some (uint.nat p.1)) γA πJ Lk ⟨metaIdx D0, metaIdx D0, W64 0, false⟩
          (config.backendPathOf cfg.DataDir') γB2 (bootP (storage.openLimit cfg))
          (fun _ => mvcc.api.mvccW gxJ)
          (fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
            (TMJ p.1 (futPhys πJ γB') γB' (bootP (storage.openLimit cfg)) (Ir γB') (fun _ => iprop(True))))
          (fun γB' => batchLockInv (γA.withPh (futPhys πJ γB'))
            (TMJh p.1 (γA.withPh (futPhys πJ γB')) (futPhys πJ γB') γB' (bootP (storage.openLimit cfg)) (Ir γB') (fun _ => iprop(True))))
          cfg.UnsafeNoFsync'
          (fun y => iprop(monoNatLbOwn γf (uint.nat p.1) ∗
            srvRetired ρ0 ∗
            snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb L γf)) ∗
            □ WLb L γf (uint.nat p.1) ∗
            (∃ J' : Fs.Ino, onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare y.2 J'))))
          i1 (fun γB' => PrI (γA.withPh (futPhys πJ γB'))) HkJ $$ Hs HinvA Hout Hst8
    isplitr; · iexact HIr
    iintro %_; itrivial
  -- Postcondition
  icases Hr with (He | ⟨%herr, Hcw, (⟨Hfalse, -⟩ | ⟨%p, #Hpp, %gBoot, %bk, %γA, %cil, %d, %Dn, Hbk, %hpp, ⟨%co, Hsn⟩, Hwb, Hbranch⟩)⟩)
  · iintro Hnc; imodintro; iframe Hnc; iapply HΦ; ileft; iexact He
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
  icases Hbranch with (⟨⟨%hle, %hDn, %hγm0⟩, ⟨Hlc1, HlcPin, -, -⟩, ⟨-, -, -, -, -, Hpre0b, Hcl0b, Hpre1Full, -, -, Hlw2⟩,
      %γ0, %π0, %i0, %Hk0, %hγA, Hlwh0, ⟨#Hgate0, Hobs0⟩, Hrows, Hnew⟩ |
      ⟨⟨%hlt, %hγm0⟩, ⟨Htmp, #Hcert1, #Hpre0Disc, Hpre1b, Hcl1b, ⟨%γ0old, %π0old, %gx0old, %γoold, #Hgate0old, Hcl0b⟩⟩, -,
      %γA0, %πJ, %Hk1, %is, %i1, %hγA, Hlwh1, ⟨⟨%A1g, %hA1gLen, #HA1gLb, #Hgate1⟩, HobsJ⟩, Hrows, Hnew⟩)
  · -- Kept arm (`uint.Z p.1 ≤ uint.Z (metaIdx D0)`, `Dn = D0`, `tag = r0`)
    subst Dn
    iintro Hnc
    -- Update & persist unused `γpre1 := true` so `γpre0 = true` alone implies `□ Rhk`!
    imod dghostVar_update true $$ Hpre1Full with Hpre1Full
    imod dghostVar_persist γpre1 1 true $$ Hpre1Full with #Hpre1Disc
    iunfold bootBackendRowsRXQSG at Hrows
    icases Hrows with ⟨%Hci, #HisCI, #HbtEnd, #Hseal, #Hseal0, #Hcons, #Hbh, Hthr, Happ, Hown, Hrt, HmetaB,
      #HbootM, #HbootRT0, %HγB, #HmetaSnap, %Hbe, #HhkAt, Hlate, Hpath, #Hbfile⟩
    isimp only [hbeTrue, cond, storage.openOutMH, md0, restartPendingMd] at Hpath
    icases Hpath with ⟨#HciH, ⟨%oc, Hv, Hpc, Hname⟩, -, HinoP, #Htag⟩
    imod Hbind0 $$ %d.γB %i0 Htag with #Hbind
    ihave #Hguard : selectedRestartWriterB c g.γb (γo, i0, r, γc) d.γB ρ0 γA $$ []
    · iunfold selectedRestartWriterB
      iexists d.P, mvcc.api.mvccW d.gx,
        batchLockInv γA (TM0 γA.ph d.γB d.P (Ir d.γB) (fun _ => iprop(True))),
        batchLockInv γA (TM0h γA γA.ph d.γB d.P (Ir d.γB) (fun _ => iprop(True))),
        PrI γA, kbStageIC c g.γb, Hk0 d.γB, gic, gout
      iExactEq HciH; rw [hγA.1]; rfl
    imod bornROpen_runName_closed_sel_ticket c img eqD L g γd γf (WLb L γf) js i0 γo γc ρ0 r (some D0) D0
        (config.snapDirOf cfg.DataDir') htrans
      $$ Hs HclB Hv Hpc Hlc1 HlcPin [Hname] Hnc with ⟨Hnc, Htmp, Hname, #Hfl, #Hdir, Hv⟩
    · iright; isplitr; · ipureintro; simp
      iExactEq Hname; rfl
    isimp only [md0, restartPendingMd, BModeF.at, BMode.tagOf] at Hnew
    iunfold bootBackendNewInMSelTMGH at Hnew
    icases Hnew with ⟨Hnk, Hck⟩
    iunfold backend.newPostKMGInH at Hnk
    icases Hnk with ⟨#HnBS, #HnSC, Hnk3⟩
    ihave Hbp := dataBPathQU d.γB.db (config.backendPathOf cfg.DataDir') i0 js $$ [Hname HinoP]
    · iframe HinoP; iExactEq Hname; rfl
    ihave #Hdb0' : RestartTmp.dbCert γ r0 D0 $$ []
    · iunfold RestartTmp.dbCert at Hdb0
      icases Hdb0 with ⟨#Ha0, #Hb0, #Hc0⟩
      iunfold RestartTmp.dbCert
      iframe Ha0 Hb0
      iunfold RestartTmp.dsRt at Hc0
      iunfold RestartTmp.dsRt
      icases Hc0 with (%hz0 | #Ht0 | %he0)
      · ileft; ipureintro; exact hz0
      · iright; ileft; iexact Ht0
      · by_cases hpos : 0 < uint.nat (metaIdx D0)
        · iright; iright; ipureintro; exact ite_eq_left ⟨he0, hpos⟩
        · ileft; ipureintro; word
    imodintro
    iframe Hnc
    iapply HΦ
    iright
    isplitr; · ipureintro; exact herr
    iframe Hcw
    iexists gBoot, bk, γA, π0, cil, d, D0, i0, r0, so, A0, u0, Hk0 d.γB, ρ0, γpre0, γcl0, Rhk
    iframe Hbk HsnapOpt Hwb Hlwh0 Hpre0b Hcl0b Hlw2 Hlw3 Hlw4 Hdb0' HbootRT0 HLb0 Hmv0 Hpair0 Hconf0
    isplitr
    · ipureintro; exact ⟨hbeTrue, hbd, by rw [hγm0], by rw [hγA.1], hdP⟩
    isplitr; · ipureintro; exact hshape_so
    isplitr; · rw [hpair_so]; iexact Hpp
    isplitr
    · ipureintro; rw [hpair_so]; have := uint_nat_eq p.1; have := uint_nat_eq (metaIdx D0); omega
    isplitr
    · rw [hdP, hγA.1]; iExactEq Hgate0; rfl
    isplitr
    · iintro !> #H0; imodintro; dsimp only [Rhk]; iframe H0 Hpre1Disc
    isplitl [Hthr Happ Hown Hrt HmetaB Hlate Hbp]
    · iunfold bootBackendRowsRXQSG
      iframe HisCI HbtEnd Hseal Hseal0 Hcons Hbh Hthr Happ Hown Hrt HmetaB HbootM HbootRT0 HmetaSnap HhkAt Hlate Hbfile
      isplitr; · ipureintro; exact Hci
      isplitr; · ipureintro; exact HγB
      isplitr; · ipureintro; exact Hbe
      iexists js; iexact Hbp
    isplitl [Hnk3 Hck]
    · iunfold bootBackendNewInMSelTMGH
      iframe Hck
      iunfold backend.newPostKMGInH
      rw [hdP]
      iframe HnBS HnSC Hnk3
    isplitr; · ipureintro; rw [hdP, hγm0]; exact hγA.2.2 d.γB
    isplitr
    · iintro !> %j %hrj
      have hrj' : r = some j := by
        dsimp only [r0, openTag] at hrj
        by_cases hcond : r = some (uint.nat (metaIdx D0)) ∧ 0 < uint.nat (metaIdx D0)
        · rw [ite_eq_left hcond] at hrj; cases hrj; exact hcond.1
        · rw [ite_eq_right hcond] at hrj; cases hrj
      isimp only [hrj'] at HprovLb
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
    isplitl [Hobs0]
    · iintro %hkept
      have he : eligible := hkept
      isimp only [ite_eq_left he] at Hobs0
      rw [hγA.1]
      iExactEq Hobs0; rfl
    iunfold selectedRestartQdDf
    isplitl [Hpermit Htmp]
    · iunfold bootDf; iframe Hpermit Htmp
    iunfold selectedRestartQd
    ihave Hrd : ⌜γA.rd = rd⌝ $$ []
    · ipureintro; exact HγB.2.2.2.2
    iframe Hrd Hfz Hfl Hdir
    isplitl [Hv]
    · iunfold selectedRestartActiveAt
      iframe Hmem
      iexists g, uint.nat (metaIdx D0), (γo, i0, r, γc)
      iframe Hs Hv Hguard Hbind
      ipureintro; exact ⟨hg, rfl, Nat.le_refl _⟩
    · iexists g; iframe HclB; ipureintro; exact hg
  · -- Recovery arm (`uint.Z (metaIdx D0) < uint.Z p.1`, `Dn = Dj`, `tag = some (uint.nat p.1)`)
    iintro Hnc
    iunfold bootBackendRowsRXQSG at Hrows
    icases Hrows with ⟨%Hci, #HisCI, #HbtEnd, #Hseal, #Hseal0, #Hcons, #Hbh, Hthr, Happ, Hown, Hrt, HmetaB,
      #HbootM, #HbootRT0, %HγB, #HmetaSnap, %Hbe, #HhkAt, Hlate, Hpath, #Hbfile⟩
    isimp only [storage.openOutMH, bmJ, restartPendingMd] at Hpath
    icases Hpath with ⟨#Hci1, ⟨%oc1, Hv1, #Hfl1, #Hret0, #Hdir1, #Hwl1, ⟨%J1, Hname1⟩⟩, -, HinoP, #Htag1⟩
    -- Retire old `ρ0`'s `restartOpenGateInv` with `#Hret0` to reclaim `Hlw1 : dghostVar lw (1/8) none`!
    imod restartOpenGateInv_retire γr' γ0old π0old γoold (bootP (storage.openLimit cfg)) gx0old ρ0 γpre0 γcl0 lw D0 A0
        ⊤ (CoPset.subseteq_top) $$ [$Hgate0old $Hcl0b $Hret0] with Hlw1
    imod Hbind1 $$ %d.γB %i1 Htag1 with #Hbind
    ihave #Hguard : selectedRestartWriterB c g.γb (γo', i1, some (uint.nat p.1), γc') d.γB ρ1 γA $$ []
    · iunfold selectedRestartWriterB
      iexists d.P, mvcc.api.mvccW d.gx,
        batchLockInv γA (TMJ p.1 γA.ph d.γB d.P (Ir d.γB) (fun _ => iprop(True))),
        batchLockInv γA (TMJh p.1 γA γA.ph d.γB d.P (Ir d.γB) (fun _ => iprop(True))),
        PrI γA, kbStageIC c g.γb, Hk1 d.γB, gic', gout'
      iExactEq Hci1; rw [hγA.1]; rfl
    imod dbCertS_restartImgFacts c.γ γ ρo hγcl hγboot hγmt hPin (some (uint.nat p.1)) Dn
      $$ Hsrl Hkv Hcert1 with ⟨#Hdb1, %A1, %u1, %hImg1, #HLb1, #Hmv1, #Hpair1, #Hconf1⟩
    obtain ⟨-, hm1, hLen1, hRest1, hSt1, hClm1, hAtP1, hAtV1, hCvl1, hCio1, hPurl1⟩ := hImg1
    have hidx1 : metaIdx Dn = p.1 := metaIdx_of_metaIs (by rw [← hγm0]; exact hbd.1)
    ihave #HLb1' : srvRLogLb γr'.raft A1 $$ []
    · iapply srvRLogLb_congr_cl γ γr'.raft.raft rfl A1 $$ HLb1
    ihave %hA1eq := srvRLogLb_eq_of_len γr' A1g A1 (by omega) $$ [$HA1gLb $HLb1']
    subst hA1eq
    isimp only [bmJ, restartPendingMd, BModeF.at, BMode.tagOf] at Hnew
    iunfold bootBackendNewInMSelTMGH at Hnew
    icases Hnew with ⟨Hnk, Hck⟩
    iunfold backend.newPostKMGInH at Hnk
    icases Hnk with ⟨#HnBS1, #HnSC1, Hnk3⟩
    ihave Hbp := dataBPathQU d.γB.db (config.backendPathOf cfg.DataDir') i1 J1 $$ [Hname1 HinoP]
    · iframe HinoP; iExactEq Hname1; rfl
    imodintro
    iframe Hnc
    iapply HΦ
    iright
    isplitr; · ipureintro; exact herr
    iframe Hcw
    iexists gBoot, bk, γA, πJ, cil, d, Dn, i1, some (uint.nat p.1), so, A1g, u1, Hk1 d.γB, ρ1, γpre1, γcl1, Rhk
    iframe Hbk HsnapOpt Hwb Hlwh1 Hpre1b Hcl1b Hlw1 Hlw3 Hlw4 Hdb1 HbootRT0 HLb1 Hmv1 Hpair1 Hconf1
    isplitr
    · ipureintro; exact ⟨hbeTrue, hbd, by rw [hγm0, hidx1], by rw [hγA.1], hdP⟩
    isplitr; · ipureintro; exact hshape_so
    isplitr; · rw [hpair_so]; iexact Hpp
    isplitr; · ipureintro; rw [hpair_so, hidx1]; exact Nat.le_refl _
    isplitr
    · rw [hdP, hγA.1]; iExactEq Hgate1; rfl
    isplitr
    · iintro !> #H1; imodintro; dsimp only [Rhk]; iframe Hpre0Disc H1
    isplitl [Hthr Happ Hown Hrt HmetaB Hlate Hbp]
    · iunfold bootBackendRowsRXQSG
      iframe HisCI HbtEnd Hseal Hseal0 Hcons Hbh Hthr Happ Hown Hrt HmetaB HbootM HbootRT0 HmetaSnap HhkAt Hlate Hbfile
      isplitr; · ipureintro; exact Hci
      isplitr; · ipureintro; exact HγB
      isplitr; · ipureintro; exact Hbe
      iexists J1; iexact Hbp
    isplitl [Hnk3 Hck]
    · iunfold bootBackendNewInMSelTMGH
      iframe Hck
      iunfold backend.newPostKMGInH
      rw [hdP]
      iframe HnBS1 HnSC1 Hnk3
    isplitr; · ipureintro; rw [hdP, hγm0]; exact hγA.2 d.γB
    isplitr
    · iintro !> %j %hrj; cases hrj; iapply hWLb; iexact Hwl1
    isplitr
    · rw [hSD]
      iintro !>
      iunfold Robust.SDK
      iright; iexists metaIdx Dn
      isplitr; · ipureintro; rfl
      iintro !>; iunfold bkImage.srvSnapSd; iright; rw [hidx1]; iexact Hfl1
    isplitr
    · ipureintro; exact ⟨hLen1, hRest1, hSt1, hClm1, hAtP1, hAtV1, hCvl1, hCio1, hPurl1⟩
    isplitl [HobsJ]
    · iintro %hnew
      have he : eligible := hnew
      isimp only [ite_eq_left he] at HobsJ
      rw [hγA.1]
      iExactEq HobsJ; rfl
    iunfold selectedRestartQdDf
    isplitl [Hpermit Htmp]
    · iunfold bootDf; iframe Hpermit Htmp
    iunfold selectedRestartQd
    ihave Hrd : ⌜γA.rd = rd⌝ $$ []
    · ipureintro; exact HγB.2.2.2.2
    iframe Hrd Hfz Hdir1
    isplitl [Hv1]
    · iunfold selectedRestartActiveAt
      iframe Hmem
      rw [hidx1]
      iexists g, uint.nat p.1, (γo', i1, some (uint.nat p.1), γc')
      iframe Hs Hv1 Hguard Hbind
      ipureintro; exact ⟨hg, rfl, Nat.le_refl _⟩
    isplitr
    · iexists g; iframe HclB; ipureintro; exact hg
    · rw [hidx1]; iexact Hfl1

/-- I-B, I-L, I-S, I-W, I-F. **Real restart backend caller with ZERO `openCertBRRt` / `openCertBRSel`
assumptions**: runs `bootstrapBackend.specVseSelTMGH` with `restartPendingMd`, `crLink`, `restartOpenGateInv`,
`hooks_rtHeldG_direct`, `restartGate_commitLaw_rt_lc`, shared `R := γpre0=true ∗ γpre1=true`, and
`restartOpenGateInv_beginClose` + `restartOpenGateInv_retire` reclaiming `lw1 (1/8)` on recovery! -/
theorem dataR.bootstrapBackend_holdsB_RtWired [HasExt reflectExt]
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
    (hSpecVseTMGH : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ γw γd γf,
        EtcdGrove.bootstrapBackend.specVseSelTMGH (GF := GF) cfg (((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN)
          iprop(W.sdAt γw γd γf ∗ R.CodeW (atCtxD L) γw γf)
          (R.CodeW (atCtxD L) γw γf)
          iprop(False)
          (fun s => iprop(□ (W.newestR γw s ∨ W.tornR γw)))
          (fun j => iprop(SDK (bkImage.srvSnapSd c.γsd γf) (uint.nat j) ∨ snapSaved c.γsd j))
          (fun b => iprop(⌜b = true⌝)) rd)
    (hEx : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      EtcdGrove.bootstrapBackend.existHalfIff.law (GF := GF)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
      dataStoreB c img eqD L g γd γf (WLb L γf) ∗ □ bootClosed g.γb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
      (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ runPermitB γf ∗ snapHB c L g ss)
    dataR.bootstrapBackend.specRtWired R W cfg γ k0 S rd (1 : Qp).half.half
      (selectedRestartQdDf c img eqD WLb L rd) :=
  dataR.bootstrapBackend_holdsB_RtWiredErr errNe R W c img eqD WLb γ0 γ k0 L cfg rd hdd hwne hγreg hSD hWLb hWlbMono hImgEq hMem hWlbPost hFloorNz htrans hso hT hR hSpecVseTMGH hEx

end holdsBRtWired

section memberRtWired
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

/-- `restart_backend_RtWired` for any predicate of the error (p2-su-err). -/
theorem restart_backend_RtWiredErr (Er : GoInterface → IProp etcdDistGF) [HasExt reflectExt] (a : Inputs) (L : GooseLocalGS etcdDistGF)
    [hA : ErrAny (hG := ⟨G, atCtx L⟩) Er]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (r : GName)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hc : (member c d bl i (pinInputs a)).cfgOk cfg)
    (hso : storage.snapOpensOk)
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS etcdDistGF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.specErr Er (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) walSrvMr)
    (hVal : schema.Validate.specErr Er (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let R := member c d bl i (pinInputs a)
    let C := memberDataNU c d bl i
    let γ := { c.γ with reg := r }
    let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
      dataStoreB C (image c d bl) sameImage L g γd γf (codeLbStar c d i (pinInputs a) L γf) ∗ □ bootClosed g.γb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
      (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ runPermitB γf ∗ snapHB C L g ss)
    dataR.bootstrapBackend.specRtWiredErr Er R (seamWI c d bl i L cfg) cfg γ c.γ.boot.length S true (1 : Qp).half.half
      (memberSelectedRestartQdDf c d bl i a L) := by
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
  have hSpecVseTMGH : ∀ γw γd γf,
      EtcdGrove.bootstrapBackend.specVseSelTMGHErr Er (GF := etcdDistGF) cfg (((⊤ \ ↑ciN) \ ↑dataBN) \ ↑cmtN)
        iprop((seamWI c d bl i L cfg).sdAt γw γd γf ∗ (member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf)
        ((member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf)
        iprop(False)
        (fun s => iprop(□ ((seamWI c d bl i L cfg).newestR γw s ∨ (seamWI c d bl i L cfg).tornR γw)))
        (fun j => iprop(SDK (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) (uint.nat j) ∨
          snapSaved (memberDataNU c d bl i).γsd j))
        (fun b => iprop(⌜b = true⌝)) true := fun γw γd γf =>
    wp_bootstrapBackendVseSelTMGHErr Er cfg
      iprop((seamWI c d bl i L cfg).sdAt γw γd γf ∗ (member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf)
      ((member c d bl i (pinInputs a)).CodeW (atCtx L) γw γf)
      iprop(False)
      (fun s => iprop(□ ((seamWI c d bl i L cfg).newestR γw s ∨ (seamWI c d bl i L cfg).tornR γw)))
      (w06Tk c d bl i L γf)
      (fun b => iprop(⌜b = true⌝))
      hVal (w06_vseErr c d bl i Er (pinInputs a) L cfg hc hVSE γw γd γf)
  exact dataR.bootstrapBackend_holdsB_RtWiredErr Er (member c d bl i (pinInputs a)) (seamWI c d bl i L cfg)
    (memberDataNU c d bl i) (image c d bl) sameImage (codeLbStar c d i (pinInputs a)) c.γ { c.γ with reg := r }
    c.γ.boot.length L cfg true hdd hwne rfl (fun _ _ _ => rfl)
    (fun γf j => by
      iunfold codeLbStar
      iintro (H | H)
      · ileft; iExactEq H; rfl
      · iright; iunfold ImgR.NRB; iExactEq H; rfl)
    hWlbMono rfl hMem hWlbPost hFloorNz
    (fun _ _ _ h1 h2 => h1.trans h2) hso hT hR
    hSpecVseTMGH (fresh_exist_half L)

/-- I-B, I-L, I-S, I-W, I-F. **Member-level real guarded restart backend opener (`bootstrapBackend(cfg, true)`)
with ZERO `openCertBRRt` / `openCertBRSel` assumptions!** -/
theorem restart_backend_RtWired [HasExt reflectExt] (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (r : GName)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hc : (member c d bl i (pinInputs a)).cfgOk cfg)
    (hso : storage.snapOpensOk) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let R := member c d bl i (pinInputs a)
    let C := memberDataNU c d bl i
    let γ := { c.γ with reg := r }
    let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
      dataStoreB C (image c d bl) sameImage L g γd γf (codeLbStar c d i (pinInputs a) L γf) ∗ □ bootClosed g.γb ∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
      (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ runPermitB γf ∗ snapHB C L g ss)
    dataR.bootstrapBackend.specRtWired R (seamWI c d bl i L cfg) cfg γ c.γ.boot.length S true (1 : Qp).half.half
      (memberSelectedRestartQdDf c d bl i a L) :=
  restart_backend_RtWiredErr c d bl i errNe a L (hA := errAny_errNe (hG := ⟨G, atCtx L⟩)) cfg r ht hb hc hso
    (by intros; exact wal.ValidSnapshotEntries.specErr_errNe (hG := ⟨G, atCtx L⟩) (srvWalVSE_linked (hG := ⟨G, atCtx L⟩)))
    (schema.Validate.specErr_errNe (hG := ⟨G, atCtx L⟩) (schema.wp_Validate (hG := ⟨G, atCtx L⟩)))

end X04
end memberRtWired

end Skel
end etcd_dist
end EtcdGrove
end Perennial


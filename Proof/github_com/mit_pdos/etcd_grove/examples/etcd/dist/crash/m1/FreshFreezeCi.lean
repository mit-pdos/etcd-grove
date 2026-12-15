/- I-L. (2026-12-14, #92 7710408066) **The fresh freeze pair for the real batch, without a publication premise**.
`SavedRuntimeLaws.commitReq{,D}_freezeAt_freshRt_pub` take `latePublished lw`. Here the post-save marker comes from
`freshMetaMarker_save` at the CI predicate's zero-or-published guard (`hPub`; `ciSavedFreshAt_hPub`), as
`FreshRtMeta.ci_hook_runFresh_ci`; zero is kept when the save skips the write. The pre-save read moves the marker from the
lock's witness to the actual state (`freshRtMeta_agree`), which needs the backend's claim key hooked (`hc`, a local
premise; the actual `KBReal.P d` has it).
* `ci_hook_freeze_run_freshRt_ci`, `ci_saveFreezeReq_freshRt_ci`, `commitReq_freezeAt_freshRt_ci`,
  `commitReqD_freezeAt_freshRt_ci`: the `_pub` proofs at `hc` + `hPub`.
* `freezeAt_freshClaimRow`, `freezeAtD_freshClaimRow`: `tmFreezeLaw`'s and `tmFreezeDLaw`'s bodies at one `P` with `hc`,
  at `freshClaimRow cl r lw IrB QB` and `ciSavedFreshAt g lw cl`, with `QB` monotone.
Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SavedRuntimeLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshHooksHeld
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapSendBranch

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
open Classical
namespace Skel

open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open go_etcd_io.etcd.server.v3.etcdserver.cindex _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage
open go_etcd_io.etcd.server.v3.storage.schema
open mvcc.api srvApi

section freeze_fresh_ci
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable {Rw : TRow GF}

/-- `ci_hook_freeze_run_freshRt_pub` without `latePublished lw`: the marker by `freshMetaMarker_save` at the CI predicate's guard. -/
theorem ci_hook_freeze_run_freshRt_ci (cl : Cluster) (r : Option Nat) (lw : GName)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hCP : ∀ greg gdn k tm rt,
      CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt))
    (hPub : ∀ greg gdn k tm rt, CIP greg gdn k tm rt ⊢ ⌜k = W64 0⌝ ∨ latePublished lw)
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P)
    (hc : P.hk metaName leasePrimaryClaimKeyBytes = true) (st : BSess) (s : ApplyState) (hps : s.pending = false) (Lk : TLink GF := TLink.triv)
    (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (qo : Option Qp := none) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isBackend γ P W Pk b Pb ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (CIP γA.reg γA.dn) ∗
      srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      {{ batchLocked γ P b st ∗ batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q) ∗ applyThreadOpt γA qo s ∗
          ⌜hookPre P st⌝ }}
        (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
          (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ (st' : BSess) (ui ut ur : Bool), batchLocked γ P b st' ∗
          batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q) ∗ freezeYOpt γA qo s ∗
          ⌜hookRun P st st' ui ut ur ∧ storage.saveAtZero st st'⌝ }} := by
  apply texan_of_strong _ _ _ _ _ (by rfl)
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv⟩ %Φ ⟨Hl, Hbl, Hst, %Hpre⟩ HΦ
  iunfold batchLockInv at Hbl
  icases Hbl with ⟨%mm, Hmt, HTM, Hpend, #Hreg, #Htm0⟩
  icases freshRtMeta_agree cl r lw γA.ph γ hP hc b st mm Ir Q $$ [$Hl $HTM]
    with ⟨Hl, Hhk, %Hmm, Hck, #Hrk, #HD, #Hmk, HIr⟩
  imod token_alloc with ⟨%γi, Hti⟩
  imod token_alloc with ⟨%γt, Htt⟩
  imod token_alloc with ⟨%γr, Htr⟩
  ihave #Hw := hookTM_writer hPut hUR hID hName hSafe γ P W Pk b t st γi γt γr (metaRaftTermOf st.S) hP
    Hpre (Pb := Pb) $$ [$Hpkg $Hsch $Hb $Ht]
  ihave #Hwr := hookTM_rtWriter hPut hID hName hSafe γ P W Pk b t st γi γt γr hP Hpre (Pb := Pb) $$
    [$Hpkg $Hsch $Hb $Ht]
  ihave HTM : hookTM γ P b st γi γt γr mm (metaRaftTermOf st.S) $$ [Hl Hhk]
  · unfold hookTM
    iexists st, false, false, false
    iframe Hl Hhk
    simp only [Bool.false_eq_true, ↓reduceIte]
    isplitr; · itrivial
    isplitr; · itrivial
    isplitr; · itrivial
    ipureintro; exact ⟨Hmm, by trivial, by trivial, hookRun_refl P st, fun _ _ _ => True.intro⟩
  imod applyRegd_of_threadOpt (Rw := Rw) γA qo s Lk $$ Hinv Hst with ⟨Hst, #Hrg⟩
  imod regd_mt_ge (Rw := Rw) γA mm.1 Lk $$ Hinv Hrg Hmt with ⟨Hmt, %Hge⟩
  iapply wp_fupd
  iapply (hSave ci γA.ci (CIP γA.reg γA.dn) (btIface t) (hookTM γ P b st γi γt γr) (token γi) (token γt)
    (token γr) mm (metaRaftTermOf st.S)) $$
    [HTM Hti Htt Htr] [Hmt Hpend Hst HΦ HIr Hck]
  · iframe Hcpkg Hci HTM Hti Htt Htr
  iapply (commit_freeze_auOpt (Rw := Rw) (Lk := Lk) γA qo mm s _ hps) $$ Hinv Hmt Hpend Hst
  iintro %k %s' %Hmono %Hok Hmt Hpend #Hwd HY
  isplitr
  · ipureintro; exact Hmono
  isplitr; · iintro !> %_; iframe Hw Hwr
  iintro %tm %rtm #HP0 #HrsP HTM
  ihave #HP : (⌜k = W64 0⌝ ∨ □ srvCIP cl γA.reg γA.dn k tm rtm) $$ []
  · icases HP0 with (%h0 | #H0)
    · ileft; ipureintro; exact h0
    · iright; iintro !>
      ihave ⟨#Hsc, -⟩ := hCP γA.reg γA.dn k tm rtm $$ H0
      iexact Hsc
  ihave %hrs := applyRegdF_rs γA $$ Hreg
  ihave #HrsP : rsP (GF := GF) γA.ph.rs rtm $$ [HrsP]
  · rw [hrs]; iexact HrsP
  unfold hookTM
  icases HTM with ⟨%st', %ui, %ut, %ur, Hl, Hhk, -, -, -, %Hm'⟩
  imod (hook_pairP (Rw := Rw) cl γA mm k tm rtm Hge Hmono Lk) $$ Hinv Hrg Hmt HP with ⟨Hmt, #HP', %Hb⟩
  ihave #Hrt := dsRt_after_save cl γA.ph r st.S st'.S mm k tm rtm Hmm Hm'.1 Hm'.2.1 Hb $$ []
  · iframe HD
    icases HP0 with (%hz | #Hp)
    · ileft; ipureintro; exact Or.inl hz
    · ihave ⟨-, #Hcert⟩ := hCP γA.reg γA.dn k tm rtm $$ Hp
      icases Hcert with (%hz | #Hc)
      · ileft; ipureintro; exact Or.inr hz
      · iright; iexact Hc
  ihave #Hmk' : freshMetaMarker (GF := GF) lw st'.S $$ []
  · iapply (freshMetaMarker_save lw st.S st'.S mm k tm Hmm Hm'.1 Hm'.2.2.1)
    iframe Hmk
    rw [metaAfterSave_fst]
    by_cases hk : k = W64 0
    · rw [ite_eq_left hk]
      by_cases hm0 : mm.1 = W64 0
      · ileft; ipureintro; exact hm0
      · iright
        iunfold freshMetaMarker at Hmk
        icases Hmk with (%hm82 | #Hp)
        · exfalso; exact hm0 ((metaIdx_of_metaIs Hmm).symm.trans (metaIdx_of_metaIs hm82.1))
        · iexact Hp
    · rw [ite_eq_right hk]
      icases HP0 with (%hz | #Hp)
      · exfalso; exact hk hz
      · icases hPub γA.reg γA.dn k tm rtm $$ Hp with (%hz | #Hpb)
        · exfalso; exact hk hz
        · iright; iexact Hpb
  ihave Hck : metaCk (GF := GF) γA.ph P st'.S $$ [Hck]
  · unfold metaCk; rw [claimOfP_congr Hm'.2.2.1]; iexact Hck
  imod (metaTMR_after_save (Ir := Ir) (Q := Q) (hQ := hQ) cl γA.ph γ P mm k tm rtm st'.S (metaRaftTermOf st.S) Hm'.1
      Hm'.2.1 Hb Hmono) $$
    Htp Hhk Hck Hrk HP' HrsP HIr with HTMR
  icases metaTMR_agree cl γA.ph γ hP b st' (metaAfterSave mm k tm) Ir Q $$ [$Hl $HTMR]
    with ⟨Hl, Hhk', %hm', Hck', #Hrk', HIr'⟩
  imodintro
  iapply HΦ
  iexists st', ui, ut, ur
  iframe Hl HY
  isplitl
  · unfold batchLockInv
    iexists (metaAfterSave mm k tm)
    rw [metaAfterSave_fst]
    iframe Hmt Hpend Hreg
    isplitl [Hhk' Hck' HIr']
    · iunfold freshRtMeta
      isplitr [HIr']
      · iexists st'.S
        iframe Hhk' Hck' Hrk' Hrt
        isplitr; · ipureintro; exact hm'
        iexact Hmk'
      · iExactEq HIr'; rw [metaAfterSave_fst]
    iapply termOk_after_save γA mm k tm $$ Htm0 Hwd
  · ipureintro
    refine ⟨Hm'.2.2.2.1, ?_⟩
    exact hookTM_saveAtZero st st' mm k tm rtm Hmm Hm'.1 Hm'.2.2.2.2

/-- `ci_saveFreezeReq_freshRt_pub` without `latePublished lw`. -/
theorem ci_saveFreezeReq_freshRt_ci (cl : Cluster) (r : Option Nat) (lw : GName)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hCP : ∀ greg gdn k tm rt,
      CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt))
    (hPub : ∀ greg gdn k tm rt, CIP greg gdn k tm rt ⊢ ⌜k = W64 0⌝ ∨ latePublished lw)
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (hP : ciKeys P)
    (hc : P.hk metaName leasePrimaryClaimKeyBytes = true) (hH : storage.hooksParams P) (s : ApplyState) (hps : s.pending = false)
    (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hs : Data → IProp GF)
    (qo : Option Qp := none) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ isCI ci γA.ci (CIP γA.reg γA.dn) ∗
      srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗ srvFreezeCert γA P Pr Hs ⊢
      storage.saveReq γ P (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q)) b t
        ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩ (applyThreadOpt γA qo s) (freezeYOpt γA qo s) Pr Hs := by
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hcap⟩
  unfold storage.saveReq
  iintro !> %st %stop %m %u %Φ !> ⟨Hl, Hbl, Hst, HPr, %Hpre, Hpay⟩ HΦ
  iapply wp_fupd
  iapply (ci_hook_freeze_run_freshRt_ci (Rw := Rw) cl r lw CIP hCP hPub hSave hPut hUR hID hName hSafe
    γA ci γ P W Pk b t hP hc st s hps (Lk := Lk) (Ir := Ir) (Q := Q) (hQ := hQ) (Pb := Pr) (qo := qo)) $$ [] [Hl Hbl Hst]
  · iframe #
  · iframe Hl Hbl Hst; ipureintro; exact Hpre
  iintro !> ⟨%st', %ui, %ut, %ur, Hl, Hbl, HY, %Hr⟩
  have hrb : rbData P st'.S = rbData P st.S := Hr.1.2.2.2.1
  ihave HPr : Pr (rbData P st'.S) $$ [HPr]
  · rw [hrb]; iexact HPr
  iunfold batchLockInv at Hbl
  icases Hbl with ⟨%mm, Hmt, HTM, Htok, Hreg, Hterm⟩
  ihave HY : freezeYQ γA (qo.getD (1 : Qp).half) s $$ [HY]
  · rw [← freezeYOpt_eq_Q]; iexact HY
  iunfold freezeYQ at HY
  icases HY with ⟨Hst, Hmt4, Hfzt, Hcur⟩
  icombine Hmt Hmt4 gives %Heq
  obtain ⟨_, hmm⟩ := Heq
  icases freshRtMeta_agree_read cl r lw γA.ph γ hP hc b st' mm Ir Q $$ [$Hl $HTM] with ⟨Hl, HTM, %Hm⟩
  iunfold srvFreezeCert at Hcap
  icases Hcap with ⟨#Hcap, -⟩
  imod Hcap $$ %qo %s %st'.S %mm %(And.intro Hm hmm) [Hst Hmt4 Hfzt Hcur] HPr with ⟨HY, HPr, #HHs⟩
  · rw [freezeYOpt_eq_Q]; iunfold freezeYQ; iframe
  imodintro
  iapply HΦ
  iexists st'
  iframe Hl HPr HHs Hpay HY
  isplitl [Hmt HTM Htok Hreg Hterm]
  · iunfold batchLockInv; iexists mm; iframe
  ipureintro; exact hookSaveStep_of_run hH Hr

/-- `commitReq_freezeAt_freshRt_pub` without `latePublished lw`. -/
theorem commitReq_freezeAt_freshRt_ci (cl : Cluster) (r : Option Nat) (lw : GName)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hCP : ∀ greg gdn k tm rt,
      CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt))
    (hPub : ∀ greg gdn k tm rt, CIP greg gdn k tm rt ⊢ ⌜k = W64 0⌝ ∨ latePublished lw)
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W : IProp GF)
    (b bh lgh : Loc) (hP : ciKeys P)
    (hc : P.hk metaName leasePrimaryClaimKeyBytes = true) (hH : storage.hooksParams P) (s : ApplyState)
    (hps : s.pending = false) (Lk : TLink GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (qo : Option Qp := none) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      backend.hooksAt b (storage.hooksIface bh) ∗
      backend.isBackendS γ P W (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q))
        (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q)) iprop(True) b Pr Hk ∗
      srvFreezeCert γA P Pr Hk ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      backend.commitReq γ P (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q))
        (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q)) iprop(True) b
        (applyThreadOpt γA qo s) (freezeYOpt γA qo s) Pr Hk := by
  iintro ⟨#Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hhk, #HbS, #Hcap, #Hci, #Htp, #Hinv⟩
  ihave #Hb := backend.isBackendS_isBackend γ P W _ _ _ b Pr $$ HbS
  iunfold backend.isBackendS at HbS
  icases HbS with ⟨%t, %rt, %tm, %db, %lg, %h, #Ht, -⟩
  iunfold backend.hooksAt at Hhk
  unfold backend.commitReq
  iright
  iexists t, storage.hooksIface bh
  iframe Ht Hhk
  iapply hooksReq_backendHooksR hOn γ P W _ b t bh _ lgh hH _ _ Pr Hk Hk
  iframe Hspkg Hbpkg Hsch Hh Hb Ht
  isplitr
  · iapply ci_saveFreezeReq_freshRt_ci (Rw := Rw) cl r lw CIP hCP hPub hSave hPut hUR hID hName hSafe
      γA ci γ P W _ b t hP hc hH s hps (Lk := Lk) (Ir := Ir) (Q := Q) (hQ := hQ) (Pr := Pr) (Hs := Hk) (qo := qo)
    iframe #
  iunfold srvFreezeCert at Hcap
  icases Hcap with ⟨-, #Hlast⟩
  iexact Hlast

private theorem hooksReqD_of_hooksReq_persistF (γ : BNames) (P : BParams) (Pk Pkh Sv : IProp GF) (b t : Loc)
    (h : GoInterface) (X Y0 : IProp GF) (Y : Data → IProp GF)
    {Pr : GMap GoString BktData → IProp GF} {Hk : Data → IProp GF} :
    □ (∀ st : BSess, batchLocked (GF := GF) γ P b st ∗ Pkh ∗ Y0 -∗
        |={⊤}=> batchLocked γ P b st ∗ Pkh ∗ Y st.S) ∗
      backend.hooksReq (GF := GF) γ P Pk Pkh Sv b t h X Y0 Pr Hk ⊢
      backend.hooksReqD γ P Pk Pkh Sv b t h X Y Pr Hk := by
  unfold backend.hooksReq backend.hooksReqD
  iintro ⟨#hY, %ho, %Hho, #Hs⟩
  iexists ho
  isplitr
  · ipureintro; exact Hho
  iintro !> %st %stop %m %u !> %Φ Hpre HΦ
  iapply wp_fupd
  iapply Hs $$ %st %stop %m %u Hpre
  iintro !> ⟨%st', Hl, HPkh, HSv, HY0, HPr, #HHk, Hpay, %Hstep⟩
  imod hY $$ %st' [$Hl $HPkh $HY0] with ⟨Hl, HPkh, HY⟩
  imodintro
  iapply HΦ
  iexists st'
  iframe Hl HPkh HSv HY HPr HHk Hpay
  ipureintro; exact Hstep

/-- The fresh writer uses the zero-or-published guard while saving. Its
held row is established once the hook has finished updating metadata. -/
theorem commitReqD_freezeAt_freshRt_ciHeld (Pkh : IProp GF) (cl : Cluster) (r : Option Nat) (lw : GName)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hCP : ∀ greg gdn k tm rt,
      CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt))
    (hPub : ∀ greg gdn k tm rt, CIP greg gdn k tm rt ⊢ ⌜k = W64 0⌝ ∨ latePublished lw)
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W : IProp GF)
    (b bh lgh : Loc) (hP : ciKeys P)
    (hc : P.hk metaName leasePrimaryClaimKeyBytes = true) (hH : storage.hooksParams P) (s : ApplyState)
    (hps : s.pending = false) (Lk : TLink GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (qo : Option Qp := none) :
    (□ (freezeYOpt γA qo s ∗ batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q) ={⊤}=∗
        freezeYOpt γA qo s ∗ Pkh)) ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      backend.hooksAt b (storage.hooksIface bh) ∗
      backend.isBackendS γ P W (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q))
        Pkh iprop(True) b Pr Hk ∗
      srvFreezeCert γA P Pr Hk ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      backend.commitReqD γ P (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q))
        Pkh iprop(True) b
        (applyThreadOpt γA qo s)
        (fun D => iprop(freezeYOpt γA qo s ∗ ⌜∃ t : w64, metaIs D (ciEff γA s.k, t)⌝)) Pr Hk := by
  iintro ⟨#Hhold, #Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hhk, #HbS, #Hcap, #Hci, #Htp, #Hinv⟩
  ihave #Hb := backend.isBackendS_isBackend γ P W _ _ _ b Pr $$ HbS
  iunfold backend.isBackendS at HbS
  icases HbS with ⟨%t, %rt, %tm, %db, %lg, %h, #Ht, -⟩
  iunfold backend.hooksAt at Hhk
  unfold backend.commitReqD
  iright
  iexists t, storage.hooksIface bh
  iframe Ht Hhk
  iapply hooksReqD_hold γ P _ Pkh b t _ _ (freezeYOpt γA qo s)
    (fun D => ∃ t : w64, metaIs D (ciEff γA s.k, t)) Pr Hk
  iframe Hhold
  iapply hooksReqD_of_hooksReq_persistF γ P _ _ _ b t _ _ (freezeYOpt γA qo s) _
  isplitr
  · iintro !> %st ⟨Hl, Hpk, Hfz⟩
    iunfold batchLockInv at Hpk
    icases Hpk with ⟨%mm, Hmt, HTM, Htok, Hreg, Hterm⟩
    rw [freezeYOpt_eq_Q] at *
    iunfold freezeYQ at Hfz
    icases Hfz with ⟨Hst, Hmt4, Hfzt, Hcur⟩
    icombine Hmt Hmt4 gives %Heq
    obtain ⟨_, hmm⟩ := Heq
    icases freshRtMeta_agree_read cl r lw γA.ph γ hP hc b st mm Ir Q $$ [$Hl $HTM] with ⟨Hl, HTM, %Hm⟩
    imodintro
    iframe Hl
    isplitl [Hmt HTM Htok Hreg Hterm]
    · iunfold batchLockInv; iexists mm; iframe
    iunfold freezeYQ
    iframe Hst Hmt4 Hfzt Hcur
    ipureintro
    refine ⟨mm.2, ?_⟩
    rw [← hmm]
    exact Hm
  iapply hooksReq_backendHooksR hOn γ P W _ b t bh _ lgh hH _ _ Pr Hk Hk
  iframe Hspkg Hbpkg Hsch Hh Hb Ht
  isplitr
  · iapply ci_saveFreezeReq_freshRt_ci (Rw := Rw) cl r lw CIP hCP hPub hSave hPut hUR hID hName hSafe
      γA ci γ P W _ b t hP hc hH s hps (Lk := Lk) (Ir := Ir) (Q := Q) (hQ := hQ) (Pr := Pr) (Hs := Hk) (qo := qo)
    iframe #
  iunfold srvFreezeCert at Hcap
  icases Hcap with ⟨-, #Hlast⟩
  iexact Hlast

/-- `commitReqD_freezeAt_freshRt_pub` without `latePublished lw`. -/
theorem commitReqD_freezeAt_freshRt_ci (cl : Cluster) (r : Option Nat) (lw : GName)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hCP : ∀ greg gdn k tm rt,
      CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt))
    (hPub : ∀ greg gdn k tm rt, CIP greg gdn k tm rt ⊢ ⌜k = W64 0⌝ ∨ latePublished lw)
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W : IProp GF)
    (b bh lgh : Loc) (hP : ciKeys P)
    (hc : P.hk metaName leasePrimaryClaimKeyBytes = true) (hH : storage.hooksParams P) (s : ApplyState)
    (hps : s.pending = false) (Lk : TLink GF)
    (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (qo : Option Qp := none) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      backend.hooksAt b (storage.hooksIface bh) ∗
      backend.isBackendS γ P W (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q))
        (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q)) iprop(True) b Pr Hk ∗
      srvFreezeCert γA P Pr Hk ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      backend.commitReqD γ P (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q))
        (batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q)) iprop(True) b
        (applyThreadOpt γA qo s)
        (fun D => iprop(freezeYOpt γA qo s ∗ ⌜∃ t : w64, metaIs D (ciEff γA s.k, t)⌝)) Pr Hk := by
  iintro H
  iapply commitReqD_freezeAt_freshRt_ciHeld (Rw := Rw) _ cl r lw CIP hCP hPub hOn hSave hPut hUR hID hName hSafe
    γA ci γ P W b bh lgh hP hc hH s hps Lk Pr Hk Ir Q hQ qo
  isplitr
  · iintro !> Hpair; imodintro; iexact Hpair
  iexact H

/-- **`tmFreezeLaw`'s body at the fresh claim row and `ciSavedFreshAt`**, at one backend `P` whose claim key is hooked
(`hc`), with no publication premise. -/
theorem freezeAt_freshClaimRow (cl : Cluster) (r : Option Nat) (lw g : GName) (IrB : BNames → IProp GF)
    (QB : BNames → w64 → IProp GF)
    (hQB : ∀ γB, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB γB a ==∗ QB γB b))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (Rw : TRow GF) (γA : ApplyNames) (ci : Loc) (γ : backend.BNames) (P : backend.BParams) (W : IProp GF)
    (b bh lgh : Loc) (hP : ciKeys P) (hc : P.hk metaName leasePrimaryClaimKeyBytes = true)
    (hH : storage.hooksParams P) (s : ApplyState) (hps : s.pending = false)
    (Lk : TLink GF) (Pr : GMap GoString backend.BktData → IProp GF) (Hk : backend.Data → IProp GF)
    (qo : Option Qp) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty,
          #ci⟩ lgh ∗
      backend.hooksAt b (storage.hooksIface bh) ∗
      backend.isBackendS γ P W (batchLockInv γA (freshClaimRow cl r lw IrB QB γA.ph γ P iprop(True) (fun _ => iprop(True))))
        (batchLockInv γA (freshClaimRow cl r lw IrB QB γA.ph γ P iprop(True) (fun _ => iprop(True)))) iprop(True) b Pr Hk ∗
      srvFreezeCert γA P Pr Hk ∗
      isCI ci γA.ci (ciSavedFreshAt g lw cl γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      backend.commitReq γ P (batchLockInv γA (freshClaimRow cl r lw IrB QB γA.ph γ P iprop(True) (fun _ => iprop(True))))
        (batchLockInv γA (freshClaimRow cl r lw IrB QB γA.ph γ P iprop(True) (fun _ => iprop(True))))
        iprop(True) b (applyThreadOpt γA qo s) (freezeYOpt γA qo s) Pr Hk :=
  commitReq_freezeAt_freshRt_ci (Rw := Rw) cl r lw (ciSavedFreshAt g lw cl) (ciSavedFreshAt_hCP g lw cl)
    (ciSavedFreshAt_hPub g lw cl) hOn hSave hPut hUR hID hName hSafe γA ci γ P W b bh lgh hP hc hH s hps Lk Pr Hk
    (Ir := iprop(IrB γ ∗ batchWrites lw γA.ph.q γA.ph.m0.1)) (Q := QB γ) (hQ := hQB γ) (qo := qo)

/-- **`tmFreezeDLaw`'s body at the fresh claim row and `ciSavedFreshAt`**, at one backend `P` with `hc`. -/
theorem freezeAtD_freshClaimRow (cl : Cluster) (r : Option Nat) (lw g : GName) (IrB : BNames → IProp GF)
    (QB : BNames → w64 → IProp GF)
    (hQB : ∀ γB, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB γB a ==∗ QB γB b))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (Rw : TRow GF) (γA : ApplyNames) (ci : Loc) (γ : backend.BNames) (P : backend.BParams) (W : IProp GF)
    (b bh lgh : Loc) (hP : ciKeys P) (hc : P.hk metaName leasePrimaryClaimKeyBytes = true)
    (hH : storage.hooksParams P) (s : ApplyState) (hps : s.pending = false)
    (Lk : TLink GF) (Pr : GMap GoString backend.BktData → IProp GF) (Hk : backend.Data → IProp GF)
    (qo : Option Qp) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty,
          #ci⟩ lgh ∗
      backend.hooksAt b (storage.hooksIface bh) ∗
      backend.isBackendS γ P W (batchLockInv γA (freshClaimRow cl r lw IrB QB γA.ph γ P iprop(True) (fun _ => iprop(True))))
        (batchLockInv γA (freshClaimRow cl r lw IrB QB γA.ph γ P iprop(True) (fun _ => iprop(True)))) iprop(True) b Pr Hk ∗
      srvFreezeCert γA P Pr Hk ∗
      isCI ci γA.ci (ciSavedFreshAt g lw cl γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ⊢
      backend.commitReqD γ P (batchLockInv γA (freshClaimRow cl r lw IrB QB γA.ph γ P iprop(True) (fun _ => iprop(True))))
        (batchLockInv γA (freshClaimRow cl r lw IrB QB γA.ph γ P iprop(True) (fun _ => iprop(True))))
        iprop(True) b (applyThreadOpt γA qo s)
        (fun D => iprop(freezeYOpt γA qo s ∗ ⌜∃ t : w64, metaIs D (ciEff γA s.k, t)⌝)) Pr Hk :=
  commitReqD_freezeAt_freshRt_ci (Rw := Rw) cl r lw (ciSavedFreshAt g lw cl) (ciSavedFreshAt_hCP g lw cl)
    (ciSavedFreshAt_hPub g lw cl) hOn hSave hPut hUR hID hName hSafe γA ci γ P W b bh lgh hP hc hH s hps Lk Pr Hk
    (Ir := iprop(IrB γ ∗ batchWrites lw γA.ph.q γA.ph.m0.1)) (Q := QB γ) (hQ := hQB γ) (qo := qo)

end freeze_fresh_ci

end Skel
end etcd_dist
end EtcdGrove
end Perennial

/- I-L. (2026-12-14, #92 7709218500) **The fresh counterpart of `SaveRtCert.hooks_rtHeld`**: the guarded fresh lock
`freshRtMeta cl r lw` with `Ir ∗ I` before the save (`I := batchWrites lw π.q π.m0.1` at the writer instance), the held
view `freshRtMeta … Ir Q mm ∗ heldAt γA I J mm.1` between save and commit (`J := savedWrites lw π.q π.m0.1`), and the
release back to the pre-save lock after commit.
* `ci_hook_runFreshHeld`: `ci_hook_runRtHeld` over `freshRtMeta`, preserving `freshMetaMarker` through the save by
  `freshMetaMarker_save`, whose guard (`k = 0 ∨ latePublished lw`) is the CI predicate's (`hPub`; `ciSavedFreshAt`
  carries it, `ciSavedFreshAt_hPub`), exactly as `FreshRtMeta.ci_hook_runFresh_ci`.
* `hooks_freshHeld`: `hooks_rtHeld` over it; `freshHeld_release`: `rtHeld_release` over it.
* `freshHeld_release_writes`: the writer instance (`lkCertHeld_writer`'s `I`/`J`), released by `savedWrites_release`.
No new evidence: every step reuses the restart proof's lemmas and the existing `FreshRtMeta` laws. Defs tier. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClaimRows

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Classical
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open go_etcd_io.etcd.server.v3.etcdserver.cindex _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage
open go_etcd_io.etcd.server.v3.storage.schema
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

set_option maxHeartbeats 2400000

section held
variable {gBoot : GName} {Rw : TRow GF}

/-- `ciSavedFreshAt` carries the fresh guard `hPub` asks of the CI predicate. -/
theorem ciSavedFreshAt_hPub (g lw : GName) (cl : Cluster) (greg gdn : GName) (k tm rt : w64) :
    ciSavedFreshAt (GF := GF) g lw cl greg gdn k tm rt ⊢ ⌜k = W64 0⌝ ∨ latePublished lw := by
  unfold ciSavedFreshAt
  iintro ⟨-, H⟩; iexact H

/-- `ciSavedFreshAt` projects to `hCP`'s shape (as `ciSavedAt` does in `ci_hook_runRt`). -/
theorem ciSavedFreshAt_hCP (g lw : GName) (cl : Cluster) (greg gdn : GName) (k tm rt : w64) :
    ciSavedFreshAt (GF := GF) g lw cl greg gdn k tm rt ⊢
      srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt) := by
  unfold ciSavedFreshAt ciSavedAt
  iintro ⟨⟨Hsc, (⟨%hz, -⟩ | #Hcert)⟩, -⟩
  · iframe Hsc; ileft; ipureintro; exact hz
  · iframe Hsc; iright; imodintro; iexact Hcert

/-- I-L. `ci_hook_runRtHeld` over the guarded fresh lock. -/
theorem ci_hook_runFreshHeld
    (cl : Cluster) (r : Option Nat) (lw : GName)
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
    (hP : ciKeys P) (hc : P.hk metaName leasePrimaryClaimKeyBytes = true) (st : BSess) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF) (Hk : Data → IProp GF)
    (hHk : ∀ (S : Data) (m : MetaCI), metaIs S m → uint.Z γA.ph.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl r S ∗ freshMetaMarker lw S ∗ □ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢
        □ Hk S)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (I : IProp GF) (J : w64 → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      □ (∀ (v : GMap GoString BktData) (m : w64), ⌜m ≠ W64 0⌝ -∗
        □ (Hc v m ∨ applyRetired γA) -∗ isBackend γ P W Pk b Pb) ∗ bF go!"batchTx" b ↦□ t ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      applyRegd γA ∗ lkCertHeld γA Lk Pr Hc I J ⊢
      {{ batchLocked γ P b st ∗ batchLockInv γA (freshRtMeta cl r lw γA.ph γ P Ir Q) ∗ I ∗ Pr (rbData P st.S) ∗
          ⌜hookPre P st⌝ }}
        (App (Val (ci @!! go.GoType.PointerType consistentIndex.ty @!! go!"UnsafeSave"))
          (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) #t)))
      {{ RET #(); ∃ (st' : BSess) (ui ut ur : Bool), batchLocked γ P b st' ∗
          batchLockInv γA (fun mm => iprop(freshRtMeta cl r lw γA.ph γ P Ir Q mm ∗ heldAt γA I J mm.1)) ∗
          Pr (rbData P st'.S) ∗ □ Hk st'.S ∗
          ⌜hookRun P st st' ui ut ur ∧ storage.saveAtZero st st'⌝ }} := by
  apply texan_of_strong _ _ _ _ _ (by rfl)
  iintro ⟨#Hpkg, #Hsch, #Hcpkg, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hreg, #Hlc⟩ %Φ ⟨Hl, Hbl, HI, HPr, %Hpre⟩ HΦ
  iunfold batchLockInv at Hbl
  icases Hbl with ⟨%mm, Hmt, HTM, Hpend, #HregF, #Htm⟩
  icases freshRtMeta_agree (Ir := Ir) (Q := Q) cl r lw γA.ph γ hP hc b st mm $$ [$Hl $HTM]
    with ⟨Hl, Hhk, %Hmm, Hck, #Hrk, #HD, #Hmk, HIr⟩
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
  iapply (hSave ci γA.ci (CIP γA.reg γA.dn) (btIface t) (hookTM γ P b st γi γt γr) (token γi) (token γt)
    (token γr) mm (metaRaftTermOf st.S)) $$
    [HTM Hti Htt Htr] [Hmt Hpend HΦ HIr Hck HPr HI]
  · iframe Hcpkg Hci HTM Hti Htt Htr
  iunfold lkCertHeld at Hlc
  iapply (commit_save_auL (Rw := Rw) γA mm _ Lk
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
    ihave #Hact := Hb $$ %(rbData P st.S) %k %hne []
    · isimp only [ite_eq_right hne] at HHc
      iexact HHc
    ihave #Hw := hookTM_writer hPut hUR hID hName hSafe γ P W Pk b t st γi γt γr (metaRaftTermOf st.S) hP
      Hpre (Pb := Pb) $$ [$Hpkg $Hsch $Hact $Ht]
    ihave #Hwr := hookTM_rtWriter hPut hID hName hSafe γ P W Pk b t st γi γt γr hP Hpre (Pb := Pb) $$
      [$Hpkg $Hsch $Hact $Ht]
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
      icases HP with (%hz | #Hp)
      · exfalso; exact hk hz
      · icases hPub γA.reg γA.dn k tm rtm $$ Hp with (%hz | #Hpub)
        · exfalso; exact hk hz
        · iright; iexact Hpub
  have hlow : uint.Z γA.ph.m0.1 ≤ uint.Z (metaAfterSave mm k tm).1 := by
    rw [metaAfterSave_fst]; split
    · exact Hge
    · next h => exact Int.le_trans Hge (Hmono h)
  ihave #HHk : iprop(□ Hk st'.S) $$ []
  · iapply (hHk st'.S (metaAfterSave mm k tm) Hm'.1 hlow)
    iframe Hrt Hmk'
    rw [metaAfterSave_fst, hrb]; iexact HHc
  ihave Hck : metaCk (GF := GF) γA.ph P st'.S $$ [Hck]
  · unfold metaCk; rw [claimOfP_congr Hm'.2.2.1]; iexact Hck
  imod (metaTMR_after_save (Ir := Ir) (Q := Q) (hQ := hQ) cl γA.ph γ P mm k tm rtm st'.S (metaRaftTermOf st.S) Hm'.1
      Hm'.2.1 Hb Hmono) $$
    Htp Hhk Hck Hrk HP' HrsP HIr with HTMR
  icases freshRtMeta_pack cl r lw γA.ph γ hP b st' (metaAfterSave mm k tm) Ir Q $$ [$Hl $HTMR $Hrt $Hmk']
    with ⟨Hl, HTMR⟩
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

theorem hooks_freshHeld
    (cl : Cluster) (r : Option Nat) (lw : GName)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (hCP : ∀ greg gdn k tm rt,
      CIP greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt ∗ (⌜rt = W64 0⌝ ∨ □ srvRtCert cl k rt))
    (hPub : ∀ greg gdn k tm rt, CIP greg gdn k tm rt ⊢ ⌜k = W64 0⌝ ∨ latePublished lw)
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.specGH (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γA : ApplyNames) (ci : Loc) (γ : BNames) (P : BParams) (W : IProp GF) (b t : Loc)
    (hP : ciKeys P) (hc : P.hk metaName leasePrimaryClaimKeyBytes = true) (hH : storage.hooksParams P) (Lk : TLink GF := TLink.triv) (Ir : IProp GF := iprop(True))
    (Q : w64 → IProp GF := fun _ => iprop(True))
    (hQ : ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b) := by exact metaTMR_Q_true)
    (Pr : GMap GoString BktData → IProp GF) (Hc : GMap GoString BktData → w64 → IProp GF) (Hk : Data → IProp GF)
    (hHk : ∀ (S : Data) (m : MetaCI), metaIs S m → uint.Z γA.ph.m0.1 ≤ uint.Z m.1 →
      (iprop(dsRt cl r S ∗ freshMetaMarker lw S ∗ □ (Hc (rbData P S) m.1 ∨ applyRetired γA)) : IProp GF) ⊢
        □ Hk S)
    (Pb : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (I : IProp GF) (J : w64 → IProp GF)
    (bh lg : Loc) (R : IProp GF) (G H : Data → IProp GF)
    (hPost : ∀ st st1 st' : BSess, storage.saveAtZero st st1 → hookLastStep st1 st' →
      G st.S -∗ □ Hk st1.S -∗ (⌜st' = st1⌝ ∨ □ R) -∗ G st'.S ∗ □ H st'.S) :
    let Pk := batchLockInv γA (freshRtMeta cl r lw γA.ph γ P iprop(Ir ∗ I) Q)
    let Pkh := batchLockInv γA (fun mm => iprop(freshRtMeta cl r lw γA.ph γ P Ir Q mm ∗ heldAt γA I J mm.1))
    let ix : GoInterfaceOk := ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooksG R bh ix lg ∗ ▷ □ (□ R -∗ isBackend γ P W Pk b Pb) ∗
      ▷ □ (∀ (v : GMap GoString BktData) (m : w64), ⌜m ≠ W64 0⌝ -∗
        □ (Hc v m ∨ applyRetired γA) -∗ isBackend γ P W Pk b Pb) ∗ bF go!"batchTx" b ↦□ t ∗
      isCI ci γA.ci (CIP γA.reg γA.dn) ∗ srvTermPos cl ∗ inv applyN (consInv γA Rw Lk) ∗
      regdOrLink γA γ ∗ lkCertHeld γA Lk Pr Hc I J ⊢
      hooksSpecHG G γ P Pk Pkh iprop(True) b t (storage.hooksIface bh) Pr H := by
  intro Pk Pkh ix
  iintro ⟨#Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hdirty, #Hb, #Ht, #Hci, #Htp, #Hinv, #Hrl, #Hlc⟩
  ihave #Hs : ▷ storage.saveReq γ P iprop(True) b t ix Pk Pkh Pr Hk $$ []
  · inext
    unfold storage.saveReq
    iintro !> %st %stop %m %u %Φ !> ⟨Hl, -, Hbl, HPr, %Hpre, Hpay⟩ HΦ
    imod batchLockInv_resolve (Lk := Lk) γA (freshRtMeta cl r lw γA.ph γ P iprop(Ir ∗ I) Q) γ P b st stop m u $$ [$Hinv $Hrl] Hbl Hl Hpay
      with ⟨#Hreg, Hbl, Hl, Hpay⟩
    iapply (ci_hook_runFreshHeld (Rw := Rw) cl r lw CIP hCP hPub hSave hPut hUR hID hName hSafe γA ci γ P W Pk b t hP hc st Lk Ir Q hQ
        Pr Hc Hk hHk Pb I J) $$ []
      [Hl Hbl HPr]
    · iframe #
    · iunfold batchLockInv at Hbl
      icases Hbl with ⟨%mm, Hmt, HTM, Hrest⟩
      iunfold freshRtMeta at HTM
      icases HTM with ⟨Hkey, ⟨HIr, HI⟩, HQ⟩
      iframe Hl HI HPr
      isplitl
      · iunfold batchLockInv; iexists mm; iframe Hmt Hrest
        iunfold freshRtMeta; iframe Hkey HIr HQ
      ipureintro; exact Hpre
    iintro !> ⟨%st', %ui, %ut, %ur, Hl, Hbl, HPr, #HHk, %Hr⟩
    iapply HΦ
    iexists st'
    iframe Hl Hbl HPr HHk Hpay
    ipureintro; exact hookSaveStep_of_run hH Hr
  unfold hooksSpecHG
  iright
  iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty, #bh⟩
  isplitr; · ipureintro; exact ⟨rfl, Or.inl (by unfold go_etcd_io.etcd.server.v3.storage.BackendHooks.ty; rfl)⟩
  iintro !> %st %stop %m %u %Φ !> ⟨HG, Hl, HPk, HPr, %Hpre, Hpay⟩ HΦ
  iapply (hOn R γ P W Pk iprop(True) Pb Pr Hk b t bh ix lg st
      Pk Pkh stop m u hH) $$ [Hl HPk HPr Hpay]
  · iframe Hspkg Hbpkg Hsch Hh Hs Hdirty Ht Hl HPk HPr Hpay
    ipureintro; exact Hpre
  iintro !> ⟨%st', Hl, -, HPkh, HPr, ⟨%st1, #HHs, %hz, Hd, %Hst1⟩, Hpay, %Hst⟩
  icases hPost st st1 st' hz Hst1 $$ HG HHs Hd with ⟨HG', #HHk⟩
  iapply HΦ
  iexists st'
  iframe HG' Hl HPkh HPr HHk Hpay
  ipureintro; exact Hst

/-- I-L. After commit, restore the ordinary batch in either generation. -/
theorem freshHeld_release (cl : Cluster) (r : Option Nat) (lw : GName) (γA : ApplyNames) (γ : BNames) (P : BParams) (Ir : IProp GF)
    (Q : w64 → IProp GF) (I : IProp GF) (J : w64 → IProp GF) (hJ : ∀ m, J m ⊢ I) :
    batchLockInv γA (fun mm => iprop(freshRtMeta cl r lw γA.ph γ P Ir Q mm ∗ heldAt γA I J mm.1)) ⊢
      batchLockInv γA (freshRtMeta cl r lw γA.ph γ P iprop(Ir ∗ I) Q) := by
  unfold batchLockInv freshRtMeta heldAt
  iintro ⟨%mm, Hmt, ⟨⟨Hkey, HIr, HQ⟩, HJ⟩, Hrest⟩
  iexists mm
  iframe Hmt Hkey HIr HQ Hrest
  icases HJ with (HJ | ⟨HI,-⟩)
  · iapply hJ mm.1 $$ HJ
  · iexact HI

/-- The writer instance's release: the held view at `lkCertHeld_writer`'s `I`/`J` (`batchWrites`/`savedWrites`)
returns the pre-save lock after commit, by `savedWrites_release`. -/
theorem freshHeld_release_writes (cl : Cluster) (r : Option Nat) (lw : GName) (γA : ApplyNames) (γ : BNames)
    (P : BParams) (Ir : IProp GF) (Q : w64 → IProp GF) :
    batchLockInv γA (fun mm => iprop(freshRtMeta cl r lw γA.ph γ P Ir Q mm ∗
        heldAt γA (batchWrites lw γA.ph.q γA.ph.m0.1) (savedWrites lw γA.ph.q γA.ph.m0.1) mm.1)) ⊢
      batchLockInv γA (freshRtMeta cl r lw γA.ph γ P iprop(Ir ∗ batchWrites lw γA.ph.q γA.ph.m0.1) Q) :=
  freshHeld_release cl r lw γA γ P Ir Q _ _ (fun m => savedWrites_release lw γA.ph.q γA.ph.m0.1 m)

end held

end Perennial.EtcdGrove.etcd_dist.Skel

/- Lean-first (no Rocq counterpart).

The proof of `localVnode.fixFingerTable.spec`: not written yet (over `localVnode.FindSuccessors`,
`powerOffset`, `betweenRightIncl`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__fixFingerTable
public import Chord.Spec.github_com.armon.go_chord.localVnode__FindSuccessors
public import Chord.Spec.github_com.armon.go_chord.powerOffset
public import Chord.Spec.github_com.armon.go_chord.betweenRightIncl
public import Chord.Proof.github_com.armon.go_chord.FindSucDefs
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
import all Chord.Proof.github_com.armon.go_chord.Api
import Chord.Proof.github_com.armon.go_chord.SuccList

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

/-- A list with one entry set to a nil-or-`ok` pointer keeps its entries nil-or-`ok`. -/
theorem optPtrs_set (ok : VnodeV → Prop) (l : List Loc) (i : Nat) (v : Loc) :
    ([∗list] p ∈ l, optVnodePtr (GF := GF) ok p) ⊢ optVnodePtr ok v -∗
      [∗list] p ∈ l.set i v, optVnodePtr (GF := GF) ok p := by
  iintro #H #Hv
  iapply BigSepL.bigSepL_forall_elim
  iintro %k %x %hx
  rcases List.mem_or_eq_of_mem_set (List.mem_of_getElem? hx) with hm | he
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
    iapply (BigSepL.bigSepL_lookup (Φ := fun _ p => optVnodePtr (GF := GF) ok p) hj) $$ H
  · subst he; iexact Hv

theorem localVnode.fixFingerTable.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_powerOffset : powerOffset.spec (GF := GF) (hG := hG))
    (wp_bri : betweenRightIncl.spec (GF := GF) (hG := hG))
    (wp_FS : localVnode.FindSuccessors.specS (GF := GF) (hG := hG)) :
    localVnode.fixFingerTable.spec (GF := GF) (hG := hG) := by
  intro ok lv
  wp_start as ⟨#Hcore, Htok⟩
  ihave %Hsmall := isVnodeCore_small ok lv $$ Hcore
  ihave #HI : localVnode.FindSuccessorsI (GF := GF) ok $$ []
  · iapply (wp_FS ok)
  iunfold localVnode.FindSuccessorsI at HI
  ihave #Hc2 : (∃ r : Loc, (∃ γ : GName, vnLocalG ok r lv γ) ∗ isRingShared ok r : IProp GF) $$ []
  · unfold isVnodeCore vnLocal; iexact Hcore
  icases Hc2 with ⟨%r, ⟨%γ, #Hloc⟩, #Hsh⟩
  ihave #Hloc' : (vnodePtr ok (lv.[localVnode, go!"Vnode"]) ∗ lv.[localVnode, go!"ring"] ↦□ r ∗
      (∃ γm, sync.isMutex γm (lv.[localVnode, go!"mu"]) (vnLockInv ok lv γ)) : IProp GF) $$ []
  · unfold vnLocalG; iexact Hloc
  icases Hloc' with ⟨#Hvp, #Hring, #Hmu⟩
  ihave #Hsh2 : (∃ lt t : Loc, isRingSharedAt ok r lt t : IProp GF) $$ []
  · unfold isRingShared; iexact Hsh
  icases Hsh2 with ⟨%lt, %t, #Hsat⟩
  iunfold isRingSharedAt at Hsat
  icases Hsat with ⟨%cfg, %cv, #Hcfgf, #Hcv, %Hcfg, -, -, -⟩
  iStructNamed Hcv
  ihave #Hvp' := Hvp
  iunfold vnodePtr at Hvp'
  icases Hvp' with ⟨%vv, %vid, -, #Hvv, #Hvid, -⟩
  iStructNamed Hvv
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [$Hmu] as ⟨Hlk, Hinv⟩
  iunfold vnLockInv at Hinv
  icases Hinv with ⟨%succS, %fingS, %succs, %fings, %lastf, %pred, %stab, %tmr, %started,
    Hsf, Hss, Hff, Hfs, Hlf, Hpr, Hst, Htm, Hg2, %Hinvp, #Hsp, #Hfp, #Hpp⟩
  (try wp_auto)
  wp_apply wp_Unlock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
  · iframe Hmu Hlk
    inext
    iunfold vnLockInv
    iexists succS, fingS, succs, fings, lastf, pred, stab, tmr, started
    iframe
    isplitr
    · ipureintro; exact Hinvp
    iframe #
  (try wp_auto)
  wp_apply (wp_powerOffset vv.Id' vid DFrac.discard lastf cv.hashBits') as %off ⟨-, %ob, Hob⟩
  · iframe Hvid; ipureintro; exact Hinvp.2.2.1
  (try wp_auto)
  wp_apply HI $$ [Hob Htok] as %sl %err ⟨Hob, Htok, #Herr, Hres⟩
  · iframe Hcore Hob Htok
  icases Hres with (%Hne | ⟨%He, %ps, Hps, %Hpl, #Hpv, -⟩)
  · obtain ⟨-, rfl⟩ := Hne
    (try wp_auto)
    repeat (wp_if_destruct; (try wp_auto))
    all_goals (iapply HΦ; iframe Htok Herr)
  subst He
  ihave %Hpsl := ownSlice_len $$ Hps
  (try wp_auto)
  wp_if_destruct
  · iapply HΦ; iframe Htok; iapply errOk_nil
  wp_if_destruct
  · (try wp_auto)
    iapply HΦ; iframe Htok; iapply errOk_nil
  (try wp_auto)
  have hps1 : ps.length = 1 := by
    have := Hpl.1; have : sint.nat (W64 1) = 1 := by decide
    have : sl.len ≠ W64 0 := Hif
    word
  obtain ⟨p, rfl⟩ : ∃ p, ps = [p] := by
    match ps, hps1 with
    | [p], _ => exact ⟨p, rfl⟩
  have hpn : p ≠ null := Hpl.2.2 p rfl
  ihave #Hpp := vnPrefix_head ok [p] p rfl hpn $$ Hpv
  ihave ⟨%pv, %pid, %Hpn, #Hpv', #Hpid⟩ := vnodePtr_small ok (by assumption) p $$ Hpp
  iStructNamed Hpv'
  have hl0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := by
    have : ([p] : List Loc).length = 1 := rfl
    constructor <;> word
  simp only [hl0, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index sl (sint.Z (W64 0)) [p] _ p hl0.1 $$ [Hps] as Hps
  · iframe Hps; ipureintro; rfl
  (try wp_auto)
  wp_apply wp_Lock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [] as ⟨Hlk, Hinv⟩
  · iframe Hmu
  iunfold vnLockInv at Hinv
  icases Hinv with ⟨%succS2, %fingS2, %succs2, %fings2, %lastf2, %pred2, %stab2, %tmr2, %started2,
    Hsf, Hss, Hff, Hfs, Hlf, Hpr, Hst, Htm, Hg2, %Hinvp2, #Hsp2, #Hfp2, #Hpp2⟩
  ihave %Hfsl := ownSlice_len $$ Hfs
  (try wp_auto)
  have hhb : cv.hashBits' = W64 160 := Hcfg.2
  have hlf : 0 ≤ sint.Z lastf ∧ sint.Z lastf < sint.Z fingS2.len := by
    have := Hinvp.2.2.1; have := Hinvp.2.2.2.1; have := Hinvp2.2.1; constructor <;> word
  simp only [hlf, _root_.and_self, ↓reduceIte]
  wp_apply wp_store_slice_index fingS2 (sint.Z lastf) fings2 p $$ [Hfs] as Hfs
  · iframe Hfs; ipureintro; have := Hinvp2.2.1; constructor <;> word
  ihave #Hfp3 := optPtrs_set ok fings2 (sint.Z lastf).toNat p $$ Hfp2 [Hpp]
  · iunfold optVnodePtr; iright; iexact Hpp
  ihave HJ : (∃ (k : w64) (fs : List Loc), "last" ∷ last_ptr ↦ k ∗ "Hfs" ∷ fingS2 ↦* fs ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k < 160 ∧ fs.length = 160⌝ ∗
      "#Hfps" ∷ [∗list] q ∈ fs, optVnodePtr ok q : IProp GF) $$ [last Hfs]
  · iexists _, _; iframe last Hfs Hfp3; ipureintro
    have := Hinvp2.2.1; simp only [List.length_set]; refine ⟨by word, by word, by word⟩
  wp_for HJ
  (try wp_auto)
  rw [hhb]
  wp_if_destruct
  · -- past the last finger
    wp_for_post
    (try wp_auto)
    wp_if_destruct
    all_goals
      (try wp_auto)
      wp_apply wp_Unlock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
      · iframe Hmu Hlk
        inext
        iunfold vnLockInv
        iexists succS2, fingS2, succs2, fs, _, pred2, stab2, tmr2, started2
        iframe
        isplitr
        · ipureintro; refine ⟨Hinvp2.1, Hk.2.2, by word, by word, Hinvp2.2.2.2.2⟩
        iframe #
      (try wp_auto)
      iapply HΦ; iframe Htok; iapply errOk_nil
  · (try wp_auto)
    wp_apply (wp_powerOffset vv.Id' vid DFrac.discard (k + W64 1) (W64 160)) as %off2 ⟨-, %ob2, Hob2⟩
    · iframe Hvid; ipureintro; word
    (try wp_auto)
    wp_apply (wp_bri vv.Id' pv.Id' off2 DFrac.discard DFrac.discard (DFrac.own 1) vid pid ob2) $$ [Hob2]
      as ⟨-, -, Hob2⟩
    · iframe Hvid Hpid Hob2
    wp_if_destruct
    all_goals first
      | (
        (try wp_auto)
        have hk1 : 0 ≤ sint.Z (k + W64 1) ∧ sint.Z (k + W64 1) < sint.Z fingS2.len := by
          have := Hinvp2.2.1; constructor <;> word
        simp only [hk1, _root_.and_self, ↓reduceIte]
        wp_apply wp_store_slice_index fingS2 (sint.Z (k + W64 1)) fs p $$ [Hfs] as Hfs
        · iframe Hfs; ipureintro; constructor <;> word
        ihave #Hfps' := optPtrs_set ok fs (sint.Z (k + W64 1)).toNat p $$ Hfps [Hpp]
        · iunfold optVnodePtr; iright; iexact Hpp
        (try wp_auto)
        wp_for_post
        (try wp_auto)
        iframe
        iexists _, _; iframe last Hfs Hfps'; ipureintro; simp only [List.length_set]
        refine ⟨by word, by word, Hk.2.2⟩)
      | (
        wp_for_post
        (try wp_auto)
        wp_if_destruct
        all_goals
          (try wp_auto)
          wp_apply wp_Unlock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
          · iframe Hmu Hlk
            inext
            iunfold vnLockInv
            iexists succS2, fingS2, succs2, fs, _, pred2, stab2, tmr2, started2
            iframe
            isplitr
            · ipureintro; refine ⟨Hinvp2.1, Hk.2.2, by word, by word, Hinvp2.2.2.2.2⟩
            iframe #
          (try wp_auto)
          iapply HΦ; iframe Htok; iapply errOk_nil)

end proof

end github_com.armon.go_chord

end Perennial

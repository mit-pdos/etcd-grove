/- Lean-first (no Rocq counterpart).

The proof of `localVnode.leave.spec`: the predecessor and first successor read under `vn.mu`;
the delegate (nil: `invokeDelegate`); `SkipSuccessor` to the predecessor and `ClearPredecessor` to
the successor through the ring's `LocalTransport`, their errors merged (`mergeErrors`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__leave
public import Chord.Spec.github_com.armon.go_chord.LocalTransport__SkipSuccessor
public import Chord.Spec.github_com.armon.go_chord.LocalTransport__ClearPredecessor
public import Chord.Spec.github_com.armon.go_chord.Ring__invokeDelegate
public import Chord.Spec.github_com.armon.go_chord.mergeErrors
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
import all Chord.Proof.github_com.armon.go_chord.Api
import Chord.Proof.github_com.armon.go_chord.SuccList

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem localVnode.leave.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_invokeDelegate : Ring.invokeDelegate.spec (GF := GF) (hG := hG))
    (wp_mergeErrors : mergeErrors.spec (GF := GF) (hG := hG))
    (wp_SkipSuccessor : LocalTransport.SkipSuccessor.spec (GF := GF) (hG := hG))
    (wp_ClearPredecessor : LocalTransport.ClearPredecessor.spec (GF := GF) (hG := hG)) :
    localVnode.leave.spec (GF := GF) (hG := hG) := by
  intro ok lv
  wp_start as ⟨#Hcore, Htok⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.armon.go_chord $$ []
  · iPkgInit
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hc2 : (∃ r : Loc, (∃ γ : GName, vnLocalG ok r lv γ) ∗ ∃ lt t : Loc,
      isRingSharedAt ok r lt t : IProp GF) $$ []
  · unfold isVnodeCore vnLocal isRingShared; iexact Hcore
  icases Hc2 with ⟨%r, ⟨%γ, #Hloc⟩, %lt, %t, #Hsh⟩
  ihave #HshR : isRingShared ok r $$ []
  · unfold isRingShared; iexists lt, t; iexact Hsh
  ihave #Hloc' : (vnodePtr ok (lv.[localVnode, go!"Vnode"]) ∗ lv.[localVnode, go!"ring"] ↦□ r ∗
      (∃ γm, sync.isMutex γm (lv.[localVnode, go!"mu"]) (vnLockInv ok lv γ)) : IProp GF) $$ []
  · unfold vnLocalG; iexact Hloc
  icases Hloc' with ⟨#Hvp, #Hring, #Hmu⟩
  ihave #Hsh' := Hsh
  iunfold isRingSharedAt at Hsh'
  icases Hsh' with ⟨%cfg, %cv, #Hcfg, #Hcv, %Hcok, #Htr, #Hrmu, #Hlt⟩
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [$Hmu] as ⟨Hlk, Hinv⟩
  iunfold vnLockInv at Hinv
  icases Hinv with ⟨%succS, %fingS, %succs, %fings, %lastf, %pred, %stab, %tmr, %started,
    Hsf, Hss, Hff, Hfs, Hlf, Hpr, Hst, Htm, Hg2, %Hinvp, #Hsp, #Hfp, #Hpp⟩
  ihave #Hspo := succList_opt ok lv succs $$ Hsp
  have Hlen := Hinvp.1
  obtain ⟨s0, Hs0⟩ : ∃ s0, succs[0]? = some s0 := by
    cases succs with
    | nil => simp at Hlen
    | cons a l => exact ⟨a, rfl⟩
  ihave #Hs0p := BigSepL.bigSepL_lookup (Φ := fun _ p => optVnodePtr (GF := GF) ok p) Hs0 $$ Hspo
  (try wp_auto)
  ihave %Hssl := ownSlice_len $$ Hss
  have h0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z succS.len := by
    have := Hssl.1; constructor <;> word
  rw [ite_eq_left h0]
  wp_apply (wp_load_slice_index succS (sint.Z (W64 0)) succs (DFrac.own 1) s0 h0.1) $$ [Hss] as Hss
  · iframe Hss; ipureintro; simpa using Hs0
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
  wp_apply (wp_invokeDelegate ok r) as %ch -
  · iframe HshR
  (try wp_auto)
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ vn_ptr ↦ lv ∗ pred_ptr ↦ pred ∗
      trans_ptr ↦ interface.mkOk (go.GoType.PointerType LocalTransport.ty) #lt ∗ threadTok ∗
      ∃ e : GoInterface, err_ptr ↦ e ∗ errOk e))) $$ [vn pred trans err Htok]
  · wp_if_destruct
    · (try wp_auto)
      iframe
      iapply errOk_nil
    · iunfold optVnodePtr at Hpp
      icases Hpp with (%Hn | #Hpv)
      · exact absurd Hn Hif
      (try wp_auto)
      wp_apply (wp_SkipSuccessor ok r lt t pred (lv.[localVnode, go!"Vnode"])) $$ [Htok]
        as %e1 ⟨Htok, #He1⟩
      · iframe Hsh Hpv Hvp Htok
      (try wp_auto)
      iframe
      isplitr
      · ipureintro; rfl
      iexact He1
  iintro %v ⟨%hv, vn, pred, trans, Htok, %e1, err, #He1⟩
  subst hv
  (try wp_auto)
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ threadTok ∗
      ∃ e : GoInterface, err_ptr ↦ e ∗ errOk e))) $$ [vn succ trans err Htok]
  · wp_if_destruct
    · (try wp_auto)
      iframe
      iexact He1
    · iunfold optVnodePtr at Hs0p
      icases Hs0p with (%Hn | #Hsv)
      · exact absurd Hn Hif
      (try wp_auto)
      wp_apply (wp_ClearPredecessor ok r lt t s0 (lv.[localVnode, go!"Vnode"])) $$ [Htok]
        as %e2 ⟨Htok, #He2⟩
      · iframe Hsh Hsv Hvp Htok
      wp_apply (wp_mergeErrors e1 e2) as %e3 #He3
      · iframe He1 He2
      (try wp_auto)
      iframe
      isplitr
      · ipureintro; rfl
      iexact He3
  iintro %v ⟨%hv, Htok, %e3, err, #He3⟩
  subst hv
  (try wp_auto)
  iapply HΦ
  iframe Htok He3

end proof

end github_com.armon.go_chord

end Perennial

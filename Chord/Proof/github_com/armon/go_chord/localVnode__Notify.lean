/- Lean-first (no Rocq counterpart).

The proof of `localVnode.Notify.spec`: under `vn.mu` (`vnLockInv`), `maybe_pred` (nil or `ok`)
may become the predecessor (`between`'s answer is not needed: either predecessor keeps the
invariant), and the successors are copied (`make`, `copy`: 8 entries, each nil or `ok`); the
delegate is nil (`Ring.invokeDelegate`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__Notify
public import Chord.Spec.github_com.armon.go_chord.Ring__invokeDelegate
public import Chord.Spec.github_com.armon.go_chord.between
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

theorem localVnode.Notify.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_between : between.spec (GF := GF) (hG := hG))
    (wp_invokeDelegate : Ring.invokeDelegate.spec (GF := GF) (hG := hG)) :
    localVnode.Notify.spec (GF := GF) (hG := hG) := by
  intro ok lv mp
  wp_start as ⟨#Hcore, #Hmp⟩
  ihave #Hcore' := Hcore
  unfold isVnodeCore vnLocal vnLocalG
  icases Hcore' with ⟨%r, ⟨%γ, #Hvp, #Hring, #Hmu⟩, #Hsh⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [$Hmu] as ⟨Hlk, Hinv⟩
  iunfold vnLockInv at Hinv
  icases Hinv with ⟨%succS, %fingS, %succs, %fings, %lastf, %pred, %stab, %tmr, %started,
    Hsf, Hss, Hff, Hfs, Hlf, Hpr, Hst, Htm, Hg2, %Hinvp, #Hsp, #Hfp, #Hpp⟩
  ihave #Hspo := succList_opt ok lv succs $$ Hsp
  (try wp_auto)
  -- the outer `if`: the predecessor `mp` or kept, `changed` some boolean
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ vn_ptr ↦ lv ∗ maybe_pred_ptr ↦ mp ∗
      ∃ (pred' : Loc) (ch : Bool), lv.[localVnode, go!"predecessor"] ↦ pred' ∗ optVnodePtr ok pred' ∗
        changed_ptr ↦ ch))) $$ [vn maybe_pred changed Hpr]
  · -- the condition
    wp_bind (If (Val _) _ _)
    iapply (wp_wand (Φ := fun v => iprop(∃ b : Bool, ⌜v = #b⌝ ∗ vn_ptr ↦ lv ∗
        maybe_pred_ptr ↦ mp ∗ lv.[localVnode, go!"predecessor"] ↦ pred))) $$ [vn maybe_pred Hpr]
    · wp_if_destruct
      · iexists false; iframe; ipureintro; rfl
      ihave #Hmp' := Hmp
      iunfold optVnodePtr at Hmp'
      icases Hmp' with (%Hn | #Hmpv)
      · exact absurd Hn Hif
      ihave #Hpp' := Hpp
      iunfold optVnodePtr at Hpp'
      icases Hpp' with (%Hn | #Hpv)
      · subst Hn
        wp_auto
        iexists true; iframe; ipureintro; rfl
      iunfold vnodePtr at Hpv Hmpv
      icases Hpv with ⟨%v1, %id1, %Hnn1, #Hv1, #Hid1, %Hok1⟩
      icases Hmpv with ⟨%v2, %id2, %Hnn2, #Hv2, #Hid2, %Hok2⟩
      ihave #Hvp' := Hvp
      iunfold vnodePtr at Hvp'
      icases Hvp' with ⟨%v0, %id0, %Hnn0, #Hv0, #Hid0, %Hok0⟩
      iStructNamed Hv1
      iStructNamed Hv2
      iStructNamed Hv0
      wp_if_destruct
      · exact (Hnn1 rfl).elim
      wp_apply wp_between as ⟨-, -, -⟩
      · iframe Hid1 Hid0 Hid2
      iexists _; iframe; ipureintro; rfl
    iintro %v ⟨%b, %Hv, vn, maybe_pred, Hpr⟩
    subst Hv
    cases b
    · wp_auto
      iframe
      isplitr
      · ipureintro; rfl
      iexact Hpp
    · ihave #Hmp' := Hmp
      wp_auto
      iframe
      isplitr
      · ipureintro; rfl
      iexact Hmp'
  iintro %v ⟨%Hv, vn, maybe_pred, %pred', %ch, Hpr, #Hpp', changed⟩
  subst Hv
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hss
  wp_apply (wp_slice_make2 (V := Loc) succS.len) as %nsl ⟨Hn, -⟩
  · ipureintro; exact Hlen.2
  (try wp_auto)
  wp_apply (wp_slice_copy nsl _ succS succs (DFrac.own 1)) $$ [Hn Hss] as %cn ⟨-, Hn, Hss⟩
  · iframe Hn Hss
  have hcopy : ∀ z : Loc, (succs.take (List.replicate (sint.nat succS.len) z).length ++
      (List.replicate (sint.nat succS.len) z).drop succs.length) = succs := by
    intro z
    simp only [List.length_replicate]
    rw [← Hlen.1]
    simp
  rw [hcopy]
  (try wp_auto)
  wp_apply wp_Unlock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
  · iframe Hmu Hlk
    inext
    iunfold vnLockInv
    iexists succS, fingS, succs, fings, lastf, pred', stab, tmr, started
    iframe
    isplitr
    · ipureintro; exact Hinvp
    iframe Hsp Hfp Hpp'
  cases ch
  · wp_auto
    iapply HΦ
    isplitr
    · ipureintro; rfl
    iexists succs
    iframe Hn Hspo
    ipureintro; exact Hinvp.1
  · ihave #Hcfg : (∃ cfg : Loc, r.[Ring, go!"config"] ↦□ cfg) $$ []
    · unfold isRingShared isRingSharedAt
      icases Hsh with ⟨%lt, %t, %cfg, %cv, #Hc, -⟩
      iexists cfg; iexact Hc
    icases Hcfg with ⟨%cfg, #Hcfg⟩
    wp_auto
    wp_apply wp_invokeDelegate ok r as %c -
    · iexact Hsh
    (try wp_auto)
    iapply HΦ
    isplitr
    · ipureintro; rfl
    iexists succs
    iframe Hn Hspo
    ipureintro; exact Hinvp.1

end proof

end github_com.armon.go_chord

end Perennial

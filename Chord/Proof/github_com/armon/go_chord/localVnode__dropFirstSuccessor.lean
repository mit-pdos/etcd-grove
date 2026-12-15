/- Lean-first (no Rocq counterpart).

The proof of `localVnode.dropFirstSuccessor.spec`: under `vn.mu`, if `successors[0]` is still `s`
(non-nil, so the flag `started` is true), the shift left (`copy`) and the last entry nil keep the
invariant (`succShape_shiftLeft`, `optPtrs_of_mem`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__dropFirstSuccessor
public import Chord.Proof.github_com.armon.go_chord.SuccShift
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
import all Chord.Proof.github_com.armon.go_chord.Api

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

theorem localVnode.dropFirstSuccessor.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    localVnode.dropFirstSuccessor.spec (GF := GF) (hG := hG) := by
  intro ok lv s
  wp_start as ⟨#Hcore, #Hsv⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hc2 : (∃ r : Loc, (∃ γ : GName, vnLocalG ok r lv γ) ∗ isRingShared ok r : IProp GF) $$ []
  · unfold isVnodeCore vnLocal; iexact Hcore
  icases Hc2 with ⟨%r, ⟨%γ, #Hloc⟩, #Hsh⟩
  ihave #Hloc' : (vnodePtr ok (lv.[localVnode, go!"Vnode"]) ∗ lv.[localVnode, go!"ring"] ↦□ r ∗
      (∃ γm, sync.isMutex γm (lv.[localVnode, go!"mu"]) (vnLockInv ok lv γ)) : IProp GF) $$ []
  · unfold vnLocalG; iexact Hloc
  icases Hloc' with ⟨#Hvp, #Hring, #Hmu⟩
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [] as ⟨Hlk, Hinv⟩
  · iframe Hmu
  iunfold vnLockInv at Hinv
  icases Hinv with ⟨%succS, %fingS, %succs, %fings, %lastf, %pred, %stab, %tmr, %started,
    Hsf, Hss, Hff, Hfs, Hlf, Hpr, Hst, Htm, Hg2, %Hinvp, #Hsp, #Hfp, #Hpp⟩
  have Hlen := Hinvp.1
  obtain ⟨s0, Hs0⟩ : ∃ s0, succs[0]? = some s0 := by
    cases succs with
    | nil => simp at Hlen
    | cons a l => exact ⟨a, rfl⟩
  ihave #Hs0p := BigSepL.bigSepL_lookup (Φ := fun _ p => optVnodePtr (GF := GF) ok p) Hs0 $$ Hsp
  (try wp_auto)
  ihave %Hssl := ownSlice_len $$ Hss
  have h0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z succS.len := by
    have := Hssl.1; constructor <;> word
  rw [ite_eq_left h0]
  wp_apply (wp_load_slice_index succS (sint.Z (W64 0)) succs (DFrac.own 1) s0 h0.1) $$ [Hss] as Hss
  · iframe Hss; ipureintro; simpa using Hs0
  (try wp_auto)

  wp_if_destruct
  · ihave %Hwf := ownSlice_wf $$ Hss
    have hn8 : sint.Z succS.len = 8 := by have := Hssl.1; word
    have hs1 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z succS.len ∧
        sint.Z succS.len ≤ sint.Z succS.cap := ⟨by word, by word, Hwf.2⟩
    rw [ite_eq_left hs1]
    (try wp_auto)
    have hs2 : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z succS.len ∧
        sint.Z succS.len ≤ sint.Z succS.cap := ⟨by word, by word, Hwf.2⟩
    rw [ite_eq_left hs2]
    wp_apply (wp_slice_copy_within succS succs (W64 0) succS.len (W64 1) succS.len
      ⟨by word, by word, by word⟩ ⟨by word, by word, by word⟩) $$ [Hss] as %n ⟨-, Hss⟩
    · iexact Hss
    have hn8' : sint.nat succS.len = 8 := by word
    rw [hn8']
    (try wp_auto)
    have h7 : 0 ≤ sint.Z (succS.len - W64 1) ∧ sint.Z (succS.len - W64 1) < sint.Z succS.len := by
      constructor <;> word
    rw [ite_eq_left h7]
    have h7' : (sint.Z (succS.len - W64 1)).toNat = 7 := by word
    wp_apply (wp_store_slice_index succS (sint.Z (succS.len - W64 1)) _ null) $$ [Hss] as Hss
    · iframe Hss; ipureintro; simp only [List.length_append, List.length_take, List.length_drop,
        subslice, Hlen]; constructor <;> word
    rw [h7', shiftLeft_eq succs Hlen]
    ihave %hsn : ⌜s ≠ null⌝ $$ [Hsv]
    · iunfold vnodePtr at Hsv
      icases Hsv with ⟨%v, %id, %h, -⟩
      ipureintro; exact h
    subst Hif
    have hhd : succs.head? = some s0 := by
      rw [List.head?_eq_getElem?]; exact Hs0
    obtain ⟨-, hfl, hl0, hl1, hsh, hst⟩ := Hinvp
    ihave #Hnull : optVnodePtr (GF := GF) ok null $$ []
    · iunfold optVnodePtr; ileft; ipureintro; rfl
    ihave #Hnew := optPtrs_of_mem (GF := GF) ok succs (List.drop 1 succs ++ [null]) null
      (by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact Or.inl (List.mem_of_mem_drop hx)
        · simp at hx; exact Or.inr (Or.inl hx)) $$ Hsp Hnull
    (try wp_auto)
    wp_apply wp_Unlock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
    · iframe Hmu Hlk
      inext
      iunfold vnLockInv
      iexists succS, fingS, List.drop 1 succs ++ [null], fings, lastf, pred, stab, tmr, started
      iframe
      isplitr
      · ipureintro
        refine ⟨by simp [Hlen], hfl, hl0, hl1, succShape_shiftLeft succs s0 hhd hsn hsh, ?_⟩
        intro hf
        exact absurd (hst hf s0 (List.mem_of_getElem? Hs0)) hsn
      iframe #
    (try wp_auto)
    iapply HΦ
    itrivial
  · (try wp_auto)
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
    iapply HΦ
    itrivial

end proof

end github_com.armon.go_chord

end Perennial

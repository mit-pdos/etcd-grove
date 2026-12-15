/- Lean-first (no Rocq counterpart).

The proof of `localVnode.firstSuccessor.spec`: `successors[0]` read under `vn.mu` (the deferred unlock
restores the invariant unchanged).
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__firstSuccessor
public import Chord.Proof.github_com.armon.go_chord.SuccShift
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

theorem localVnode.firstSuccessor.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    localVnode.firstSuccessor.spec (GF := GF) (hG := hG) := by
  intro ok lv r γ
  wp_start as ⟨#Hcore, #Hloc⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hloc' : (vnodePtr ok (lv.[localVnode, go!"Vnode"]) ∗ lv.[localVnode, go!"ring"] ↦□ r ∗
      (∃ γm, sync.isMutex γm (lv.[localVnode, go!"mu"]) (vnLockInv ok lv γ)) : IProp GF) $$ []
  · unfold vnLocalG; iexact Hloc
  icases Hloc' with ⟨#Hvp, #Hring, #Hmu⟩
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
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
  icases flag_witness γ started succs s0 Hinvp.2.2.2.2.2 (List.mem_of_getElem? Hs0) $$ Hg2
    with ⟨Hg2, #Hw⟩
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
  iframe Hs0p Hw

end proof

end github_com.armon.go_chord

end Perennial

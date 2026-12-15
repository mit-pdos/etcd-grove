/- Lean-first (no Rocq counterpart).

The proof of `localVnode.GetPredecessor.spec`: the predecessor read under `vn.mu` (`vnLockInv`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__GetPredecessor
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

theorem localVnode.GetPredecessor.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    localVnode.GetPredecessor.spec (GF := GF) (hG := hG) := by
  intro ok lv
  wp_start as #Hcore
  unfold isVnodeCore vnLocal vnLocalG
  icases Hcore with ⟨%r, ⟨%γ, #Hvp, #Hring, #Hmu⟩, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [] as ⟨Hlk, Hinv⟩
  · iframe Hmu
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
  iapply HΦ
  iframe Hpp
  ipureintro; rfl

end proof

end github_com.armon.go_chord

end Perennial

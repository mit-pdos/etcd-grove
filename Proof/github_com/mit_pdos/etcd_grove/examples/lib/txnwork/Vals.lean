/-
Lean-first (no Rocq counterpart).

The proof of `Vals`: the loop appends `valName(i)` for each `i` below `NVals`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Vals
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.valName
@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem Vals.wp_proof (wp_valName : valName.spec (GF := GF) (hG := hG)) :
    Vals.spec (GF := GF) (hG := hG) := by
  wp_start as #Hpk
  wp_auto
  wp_apply wp_slice_make3 (V := GoString) (W64 0) (W64 8) (by constructor <;> word)
    as %o0 ⟨Ho, Hocap, -⟩
  ihave Hocap := ownSliceCapZero_ownSliceCap $$ Hocap
  rw [List.replicate_zero]
  ihave HI : (∃ (i : w64) (o : GoSlice),
      "i" ∷ i_ptr ↦ i ∗ "out" ∷ out_ptr ↦ o ∗
      "Ho" ∷ o ↦* ((List.range (uint.nat i)).map valNameL) ∗
      "Hocap" ∷ ownSliceCap GoString o (DFrac.own 1) ∗
      "%Hi" ∷ ⌜uint.Z i ≤ 8⌝ : IProp GF) $$ [i out Ho Hocap]
  · iexists W64 0, o0
    rw [show uint.nat (W64 0) = 0 from rfl, List.range_zero, List.map_nil]
    iframe
    ipureintro; word
  wp_for HI
  have h8 : uint.Z (W64 8) = 8 := by word
  rw [h8]
  rcases Classical.em (uint.Z i < 8) with hc | hc
  · simp only [hc, _root_.decide_true, ↓reduceIte]
    wp_auto
    wp_apply wp_valName
    · iexact Hpk
    wp_apply wp_slice_literal (l := [valNameL (uint.nat i)])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, _⟩
    wp_apply wp_slice_append $$ [$Ho $Hocap $Hl1] as %o' ⟨Ho, Hocap, -⟩
    wp_for_post
    iframe
    iexists i + W64 1, o'
    have h1 : uint.nat (i + W64 1) = uint.nat i + 1 := by word
    rw [h1, List.range_succ, List.map_append, List.map_singleton]
    iframe
    ipureintro; word
  · simp only [hc, _root_.decide_false, ↓reduceIte, Bool.false_eq_true]
    wp_auto
    have h : uint.nat i = 8 := by word
    have hl : (List.range (uint.nat i)).map valNameL = valsL := by rw [h]; rfl
    rw [hl]
    iapply HΦ
    isplitl [Ho]
    · iexact Ho
    · iexact Hocap

end proof

end etcd_txnlin
end EtcdGrove
end Perennial

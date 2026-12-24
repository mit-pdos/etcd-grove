/-
`SortFunc` over a comparison function that is right only on the elements that satisfy `P`: Perennial's proof
(`Perennial/Proof/slices/SortFunc.lean`), with the elements compared shown to satisfy it.
-/
module

public import Spec.slices.SortFuncOn
public import Perennial.Spec.math.bits.Len
public import Spec.slices.pdqsortCmpFuncOn
public import Perennial.Proof.slices.PdqSortBasics
public import Proof.slices.SortOnDefs
public import Perennial.Proof.slices.OrderedBasics

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.ProgramLogic Iris.Std
open Iris.BI hiding decide_true

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : slices.Assumptions]

theorem slices.SortFunc.wp_proofOn
    (wp_Len : math.bits.Len.spec (GF := GF) (hG := hG))
    (wp_pdqsortCmpFunc : slices.pdqsortCmpFunc.specOn (GF := GF) (hG := hG)) :
    slices.SortFunc.specOn (GF := GF) (hG := hG) := by
  intro E _ _ Et _ P R S _ data cmp_code xs SWO HP
  have HP : ∀ x ∈ xs, P x := HP
  wp_start as H
  iNamed H
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hxs
  wp_apply wp_Len with %l _
  wp_apply wp_pdqsortCmpFunc P R data (W64 0) data.len l cmp_code xs (by sort_on) $$ [Hxs]
    with %xs' ⟨Hxs, %Hperm, %Hsorted, %Houtside⟩
  · iframe Hxs; iframe #; ipureintro
    refine ⟨by word, ?_⟩
    unfold header; simp
  iapply HΦ
  iframe Hxs
  ipureintro
  refine ⟨Hperm, ?_⟩
  intro i j xi xj Hi Hj Hij
  apply isSortedSeg_is_sorted R xs' _ i j xi xj Hij Hi Hj
  rw [← Hperm.length_eq, Hlen.1]
  exact Hsorted

end proof

end Perennial

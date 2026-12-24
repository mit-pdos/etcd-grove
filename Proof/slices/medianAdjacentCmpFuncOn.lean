/-
`medianAdjacentCmpFunc` over a comparison function that is right only on the elements that satisfy `P`: Perennial's proof
(`Perennial/Proof/slices/medianAdjacentCmpFunc.lean`), with the elements compared shown to satisfy it.
-/
module

public import Spec.slices.medianAdjacentCmpFuncOn
public import Spec.slices.medianCmpFuncOn
public import Perennial.Proof.slices.PartitionBasics
public import Proof.slices.SortOnDefs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false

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

theorem slices.medianAdjacentCmpFunc.wp_proofOn
    (wp_medianCmpFunc : slices.medianCmpFunc.specOn (GF := GF) (hG := hG)) :
    slices.medianAdjacentCmpFunc.specOn (GF := GF) (hG := hG) := by
  intro E _ _ Et _ P R _ data a swaps_l cmp_code dq xs swaps HP
  have HP : ∀ x ∈ xs, P x := HP
  wp_start as H
  iNamed H
  wp_auto
  wp_apply wp_medianCmpFunc P R data (a - W64 1) a (a + W64 1) swaps_l cmp_code dq xs swaps (by sort_on)
    $$ [Hxs Hswaps] with %r %sw ⟨Hxs, %Hr, Hswaps⟩
  · iframe; iframe #; ipureintro; word
  iapply HΦ; iframe; ipureintro
  rcases Hr with rfl | rfl | rfl <;> word

end proof

end Perennial

/-
`order2CmpFunc` over a comparison function that is right only on the elements that satisfy `P`: Perennial's proof
(`Perennial/Proof/slices/order2CmpFunc.lean`), with the elements compared shown to satisfy it.
-/
module

public import Spec.slices.order2CmpFuncOn
public import Perennial.Proof.slices.SortBasics
public import Proof.slices.SortOnDefs

@[expose] public section

set_option linter.iris.style.nameCheck false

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

theorem slices.order2CmpFunc.wp_proofOn : slices.order2CmpFunc.specOn (GF := GF) (hG := hG) := by
  intro E _ _ Et _ P R _ data a b swaps_l cmp_code dq xs swaps xa xb Ha_bound Hb_bound HP
  have HP : ∀ x ∈ xs, P x := HP
  wp_start as H
  iNamed H
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hxs
  have := lookup_lt_Some Hxa
  have := lookup_lt_Some Hxb
  slice_index_if
  wp_apply wp_load_slice_index data (sint.Z b) xs dq xb Hb_bound $$ [Hxs] with Hxs
  · iframe Hxs; ipureintro; exact Hxb
  slice_index_if
  wp_apply wp_load_slice_index data (sint.Z a) xs dq xa Ha_bound $$ [Hxs] with Hxs
  · iframe Hxs; ipureintro; exact Hxa
  unfold cmpImplementsOn
  wp_apply Hcmp $$ [] with %r %Hr
  · ipureintro; exact ⟨onLookup HP (List.Perm.refl _) Hxb, onLookup HP (List.Perm.refl _) Hxa⟩
  wp_if_destruct
  · iapply HΦ
    iframe
    ipureintro
    right; exact ⟨rfl, rfl, Hr.1 (by word)⟩
  · iapply HΦ
    iframe
    ipureintro
    left; exact ⟨rfl, rfl, fun h => Hif (by have := Hr.2 h; word)⟩

end proof

end Perennial

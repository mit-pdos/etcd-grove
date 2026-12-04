/-
The proof of `Spec/google_golang_org/protobuf/types/known/wrapperspb/StringValue__PbModelClone.lean`: a new
`StringValue{}` (the empty content), `PbModelMergeFrom` of the receiver into it (`strValMergeC_empty`).
-/
module

public import Spec.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelClone
public import Spec.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelMergeFrom

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.protobuf.types.known Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb WrappersPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.protobuf.types.known.wrapperspb.Assumptions]

set_option goose.wp.extras true

theorem StringValue.PbModelClone.wp_proof
    (wp_MergeFrom : StringValue.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    StringValue.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | #Hro)
  · exfalso; exact Hif Hn
  ihave %Huf : ⌜ufWire strValSchema c.uf⌝ $$ [Hro]
  · iunfold strValRoC at Hro
    icases Hro with ⟨-, -, -, %H⟩
    ipureintro; exact H
  ihave Hst : strValDecSt (GF := GF) «$r0_ptr» strValEmpty $$ [«$r0»]
  · unfold strValDecSt
    iexists _
    iframe «$r0»
    simp only [strValEmpty]
    isplitr
    · ipureintro; exact rfl
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply +noauto (wp_MergeFrom «$r0_ptr» strValEmpty l c) $$ [Hst] as Hst
  · iframe; iright; iexact Hro
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), strValMergeC_empty]
  wp_auto
  iapply HΦ
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif)]
  iexists «$r0_ptr»
  isplitr
  · ipureintro; rfl
  iapply strValDecSt_own _ c Huf
  iexact Hst

end proof

end EtcdGrove
end Perennial

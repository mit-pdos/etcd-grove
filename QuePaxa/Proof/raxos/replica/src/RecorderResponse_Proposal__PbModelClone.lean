/-
The proof of `QuePaxa/Spec/raxos/replica/src/RecorderResponse_Proposal__PbModelClone.lean`: a new
`RecorderResponse_Proposal{}` (the empty content), `PbModelMergeFrom` of the receiver into it (`qpRrPropMergeC_empty`).
-/
module

public import QuePaxa.Spec.raxos.replica.src.RecorderResponse_Proposal__PbModelClone
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse_Proposal__PbModelMergeFrom

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb QpxPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.replica.src.Assumptions]

set_option goose.wp.extras true

theorem QpxRecorderResponse_Proposal.PbModelClone.wp_proof
    (wp_MergeFrom : QpxRecorderResponse_Proposal.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    QpxRecorderResponse_Proposal.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | #Hro)
  · exfalso; exact Hif Hn
  ihave %Huf : ⌜ufWire qpRrPropSchema c.uf⌝ $$ [Hro]
  · iunfold qpRrPropRoC at Hro
    icases Hro with ⟨-, -, -, %H⟩
    ipureintro; exact H
  ihave Hst : qpRrPropDecSt (GF := GF) «$r0_ptr» qpRrPropEmpty $$ [«$r0»]
  · unfold qpRrPropDecSt
    iexists _
    iframe «$r0»
    simp only [qpRrPropEmpty]
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl⟩
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply +noauto (wp_MergeFrom «$r0_ptr» qpRrPropEmpty l c) $$ [Hst] as Hst
  · iframe; iright; iexact Hro
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), qpRrPropMergeC_empty]
  wp_auto
  iapply HΦ
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif)]
  iexists «$r0_ptr»
  isplitr
  · ipureintro; rfl
  iapply qpRrPropDecSt_own _ c Huf
  iexact Hst

end proof

end EtcdGrove
end Perennial

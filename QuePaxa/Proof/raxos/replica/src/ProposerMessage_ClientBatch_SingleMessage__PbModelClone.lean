/-
The proof of `QuePaxa/Spec/raxos/replica/src/ProposerMessage_ClientBatch_SingleMessage__PbModelClone.lean`: a new
`ProposerMessage_ClientBatch_SingleMessage{}` (the empty content), `PbModelMergeFrom` of the receiver into it (`qpPmSingleMergeC_empty`).
-/
module

public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage__PbModelClone
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage__PbModelMergeFrom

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

theorem QpxProposerMessage_ClientBatch_SingleMessage.PbModelClone.wp_proof
    (wp_MergeFrom : QpxProposerMessage_ClientBatch_SingleMessage.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    QpxProposerMessage_ClientBatch_SingleMessage.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | #Hro)
  · exfalso; exact Hif Hn
  ihave %Huf : ⌜ufWire qpPmSingleSchema c.uf⌝ $$ [Hro]
  · iunfold qpPmSingleRoC at Hro
    icases Hro with ⟨-, -, -, %H⟩
    ipureintro; exact H
  ihave Hst : qpPmSingleDecSt (GF := GF) «$r0_ptr» qpPmSingleEmpty $$ [«$r0»]
  · unfold qpPmSingleDecSt
    iexists _
    iframe «$r0»
    simp only [qpPmSingleEmpty]
    isplitr
    · ipureintro; exact rfl
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply +noauto (wp_MergeFrom «$r0_ptr» qpPmSingleEmpty l c) $$ [Hst] as Hst
  · iframe; iright; iexact Hro
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), qpPmSingleMergeC_empty]
  wp_auto
  iapply HΦ
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif)]
  iexists «$r0_ptr»
  isplitr
  · ipureintro; rfl
  iapply qpPmSingleDecSt_own _ c Huf
  iexact Hst

end proof

end EtcdGrove
end Perennial

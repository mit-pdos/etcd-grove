/-
The proof of `QuePaxa/Spec/raxos/replica/src/ProposerMessage_ClientBatch__PbModelClone.lean`: a new
`ProposerMessage_ClientBatch{}` (the empty content), `PbModelMergeFrom` of the receiver into it (`qpPmBatchMergeC_empty`).
-/
module

public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch__PbModelClone
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch__PbModelMergeFrom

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

theorem QpxProposerMessage_ClientBatch.PbModelClone.wp_proof
    (wp_MergeFrom : QpxProposerMessage_ClientBatch.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    QpxProposerMessage_ClientBatch.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | #Hro)
  · exfalso; exact Hif Hn
  ihave %Huf := qpPmBatchRoC_valid l c $$ Hro
  ihave Hst : qpPmBatchDecSt (GF := GF) «$r0_ptr» qpPmBatchEmpty $$ [«$r0»]
  · unfold qpPmBatchDecSt
    iexists _
    iframe «$r0»
    simp only [qpPmBatchEmpty]
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · iexists []
      isplitr
      · iapply ownSlice_nil
      isplitr
      · iapply ownSliceCap_nil
      iapply BigSepL2.bigSepL2_nil.2; itrivial
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply +noauto (wp_MergeFrom «$r0_ptr» qpPmBatchEmpty l c) $$ [Hst] as Hst
  · iframe; iright; iexact Hro
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), qpPmBatchMergeC_empty]
  imod (qpPmBatchDecSt_freeze _ c Huf ⊤) $$ Hst with Hst
  wp_auto
  iapply HΦ
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif)]
  iexists «$r0_ptr»
  isplitr
  · ipureintro; rfl
  iexact Hst

end proof

end EtcdGrove
end Perennial

/-
The proof of `QuePaxa/Spec/raxos/replica/src/DecideResponse__PbModelClone.lean`: a new
`DecideResponse{}` (the empty content), `PbModelMergeFrom` of the receiver into it (`qpDecRespMergeC_empty`).
-/
module

public import QuePaxa.Spec.raxos.replica.src.DecideResponse__PbModelClone
public import QuePaxa.Spec.raxos.replica.src.DecideResponse__PbModelMergeFrom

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

theorem QpxDecideResponse.PbModelClone.wp_proof
    (wp_MergeFrom : QpxDecideResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    QpxDecideResponse.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | #Hro)
  · exfalso; exact Hif Hn
  ihave %Huf := qpDecRespRoC_valid l c $$ Hro
  ihave Hst : qpDecRespDecSt (GF := GF) «$r0_ptr» qpDecRespEmpty $$ [«$r0»]
  · unfold qpDecRespDecSt
    iexists _
    iframe «$r0»
    simp only [qpDecRespEmpty]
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
  wp_apply +noauto (wp_MergeFrom «$r0_ptr» qpDecRespEmpty l c) $$ [Hst] as Hst
  · iframe; iright; iexact Hro
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), qpDecRespMergeC_empty]
  imod (qpDecRespDecSt_freeze _ c Huf ⊤) $$ Hst with Hst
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

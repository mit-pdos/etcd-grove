/-
The proof of `QuePaxa/Spec/raxos/replica/src/RecorderResponse__PbModelClone.lean` (#37 S4 QuePaxa, pb37-h-qpx3; `mvccpb.Event`'s): a new
`RecorderResponse{}` (the empty content), `PbModelMergeFrom` of the receiver into it (`qpRrMergeC_empty`).
-/
module

public import QuePaxa.Spec.raxos.replica.src.RecorderResponse__PbModelClone
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse__PbModelMergeFrom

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

theorem QpxRecorderResponse.PbModelClone.wp_proof
    (wp_MergeFrom : QpxRecorderResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    QpxRecorderResponse.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | #Hro)
  · exfalso; exact Hif Hn
  ihave %Huf := qpRrRoC_valid l c $$ Hro
  ihave Hst : qpRrDecSt (GF := GF) «$r0_ptr» qpRrEmpty $$ [«$r0»]
  · unfold qpRrDecSt
    iexists _
    iframe «$r0»
    simp only [qpRrEmpty, optQpRrPropDec, optQpRrPropDec]
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply +noauto (wp_MergeFrom «$r0_ptr» qpRrEmpty l c) $$ [Hst] as Hst
  · iframe; iright; iexact Hro
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), qpRrMergeC_empty]
  imod (qpRrDecSt_freeze _ c Huf ⊤) $$ Hst with Hst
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

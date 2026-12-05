/-
The proof of `QuePaxa/Spec/raxos/replica/src/ProposerMessage_Proposal__PbModelUnmarshal.lean`: the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`qpPmPropDecodeC_valid`), so the decoded message, its sub-messages frozen (`qpPmPropDecSt_freeze`), is the
owned one.
-/
module

public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_Proposal__PbModelUnmarshal
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_Proposal__PbModelDecode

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

theorem QpxProposerMessage_Proposal.PbModelUnmarshal.wp_proof
    (wp_Decode : QpxProposerMessage_Proposal.PbModelDecode.spec (GF := GF) (hG := hG)) :
    QpxProposerMessage_Proposal.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold qpPmPropAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst : qpPmPropDecSt (GF := GF) l qpPmPropEmpty $$ [Hl]
  · unfold qpPmPropDecSt
    iexists _
    iframe Hl
    simp only [qpPmPropEmpty]
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl⟩
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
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
  wp_apply (wp_Decode l qpPmPropEmpty b dq bs (W64 10000) (by decide)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  cases hd : qpPmPropDecodeInto qpPmPropEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show qpPmPropDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply qpPmPropDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : qpPmPropUfValid c' := (qpPmPropDecodeC_valid hd).1
    imod (qpPmPropDecSt_freeze l c' huf ⊤) $$ Hst with Hst
    wp_auto
    iapply HΦ
    rw [show qpPmPropDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iexact Hst

end proof

end EtcdGrove
end Perennial

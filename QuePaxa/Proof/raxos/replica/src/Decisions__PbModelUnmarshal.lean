/-
The proof of `QuePaxa/Spec/raxos/replica/src/Decisions__PbModelUnmarshal.lean`: the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`qpDecsDecodeC_valid`), so the decoded message, its sub-messages frozen (`qpDecsDecSt_freeze`), is the
owned one.
-/
module

public import QuePaxa.Spec.raxos.replica.src.Decisions__PbModelUnmarshal
public import QuePaxa.Spec.raxos.replica.src.Decisions__PbModelDecode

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

theorem QpxDecisions.PbModelUnmarshal.wp_proof
    (wp_Decode : QpxDecisions.PbModelDecode.spec (GF := GF) (hG := hG)) :
    QpxDecisions.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold qpDecsAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst : qpDecsDecSt (GF := GF) l qpDecsEmpty $$ [Hl]
  · unfold qpDecsDecSt
    iexists _
    iframe Hl
    simp only [qpDecsEmpty]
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
  wp_apply (wp_Decode l qpDecsEmpty b dq bs (W64 10000) (by decide)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  cases hd : qpDecsDecodeInto qpDecsEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show qpDecsDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply qpDecsDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : qpDecsUfValid c' := qpDecsDecodeC_valid hd
    imod (qpDecsDecSt_freeze l c' huf ⊤) $$ Hst with Hst
    wp_auto
    iapply HΦ
    rw [show qpDecsDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iexact Hst

end proof

end EtcdGrove
end Perennial

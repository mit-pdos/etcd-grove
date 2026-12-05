/-
The proof of `QuePaxa/Spec/raxos/replica/src/RecorderResponse__PbModelUnmarshal.lean` (#37 S4 QuePaxa, pb37-h-qpx3; `mvccpb.Event`'s): the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`qpRrDecodeC_valid`), so the decoded message, its sub-messages frozen (`qpRrDecSt_freeze`), is the
owned one.
-/
module

public import QuePaxa.Spec.raxos.replica.src.RecorderResponse__PbModelUnmarshal
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse__PbModelDecode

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

theorem QpxRecorderResponse.PbModelUnmarshal.wp_proof
    (wp_Decode : QpxRecorderResponse.PbModelDecode.spec (GF := GF) (hG := hG)) :
    QpxRecorderResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold qpRrAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst : qpRrDecSt (GF := GF) l qpRrEmpty $$ [Hl]
  · unfold qpRrDecSt
    iexists _
    iframe Hl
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
  wp_apply (wp_Decode l qpRrEmpty b dq bs (W64 10000) (by decide)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  cases hd : qpRrDecodeInto qpRrEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show qpRrDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply qpRrDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : qpRrUfValid c' := (qpRrDecodeC_valid hd).1
    imod (qpRrDecSt_freeze l c' huf ⊤) $$ Hst with Hst
    wp_auto
    iapply HΦ
    rw [show qpRrDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iexact Hst

end proof

end EtcdGrove
end Perennial

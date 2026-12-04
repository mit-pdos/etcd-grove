/-
The proof of `QuePaxa/Spec/raxos/replica/src/DecideRequest__PbModelUnmarshal.lean`: the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`qpDecReqDecodeC_uf`), so the decoded message is the owned one (`qpDecReqDecSt_own`).
-/
module

public import QuePaxa.Spec.raxos.replica.src.DecideRequest__PbModelUnmarshal
public import QuePaxa.Spec.raxos.replica.src.DecideRequest__PbModelDecode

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

theorem QpxDecideRequest.PbModelUnmarshal.wp_proof
    (wp_Decode : QpxDecideRequest.PbModelDecode.spec (GF := GF) (hG := hG)) :
    QpxDecideRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold qpDecReqAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst : qpDecReqDecSt (GF := GF) l qpDecReqEmpty $$ [Hl]
  · unfold qpDecReqDecSt
    iexists _
    iframe Hl
    simp only [qpDecReqEmpty]
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply (wp_Decode l qpDecReqEmpty b dq bs (W64 10000)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (W64 10000 = W64 0)))] at Hok
  cases hd : qpDecReqDecodeInto qpDecReqEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show qpDecReqDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply qpDecReqDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : ufWire qpDecReqSchema c'.uf := (qpDecReqDecodeC_valid hd).1
    wp_auto
    iapply HΦ
    rw [show qpDecReqDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iapply qpDecReqDecSt_own l c' huf
    iexact Hst

end proof

end EtcdGrove
end Perennial

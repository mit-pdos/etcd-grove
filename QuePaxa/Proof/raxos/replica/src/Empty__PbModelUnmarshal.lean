/-
The proof of `QuePaxa/Spec/raxos/replica/src/Empty__PbModelUnmarshal.lean`: the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`qpEmptyDecodeC_uf`), so the decoded message is the owned one (`qpEmptyDecSt_own`).
-/
module

public import QuePaxa.Spec.raxos.replica.src.Empty__PbModelUnmarshal
public import QuePaxa.Spec.raxos.replica.src.Empty__PbModelDecode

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

theorem QpxEmpty.PbModelUnmarshal.wp_proof
    (wp_Decode : QpxEmpty.PbModelDecode.spec (GF := GF) (hG := hG)) :
    QpxEmpty.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold qpEmptyAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst : qpEmptyDecSt (GF := GF) l qpEmptyEmpty $$ [Hl]
  · unfold qpEmptyDecSt
    iexists _
    iframe Hl
    simp only [qpEmptyEmpty]
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply (wp_Decode l qpEmptyEmpty b dq bs (W64 10000)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (W64 10000 = W64 0)))] at Hok
  cases hd : qpEmptyDecodeInto qpEmptyEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show qpEmptyDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply qpEmptyDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : ufWire qpEmptySchema c'.uf := qpEmptyDecodeC_uf hd
    wp_auto
    iapply HΦ
    rw [show qpEmptyDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iapply qpEmptyDecSt_own l c' huf
    iexact Hst

end proof

end EtcdGrove
end Perennial

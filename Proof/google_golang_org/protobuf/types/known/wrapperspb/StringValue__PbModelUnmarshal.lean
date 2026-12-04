/-
The proof of `Spec/google_golang_org/protobuf/types/known/wrapperspb/StringValue__PbModelUnmarshal.lean`: the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`strValDecodeC_uf`), so the decoded message is the owned one (`strValDecSt_own`).
-/
module

public import Spec.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelUnmarshal
public import Spec.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelDecode

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.protobuf.types.known Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb WrappersPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.protobuf.types.known.wrapperspb.Assumptions]

set_option goose.wp.extras true

theorem StringValue.PbModelUnmarshal.wp_proof
    (wp_Decode : StringValue.PbModelDecode.spec (GF := GF) (hG := hG)) :
    StringValue.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold strValAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst : strValDecSt (GF := GF) l strValEmpty $$ [Hl]
  · unfold strValDecSt
    iexists _
    iframe Hl
    simp only [strValEmpty]
    isplitr
    · ipureintro; exact rfl
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply (wp_Decode l strValEmpty b dq bs (W64 10000)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (W64 10000 = W64 0)))] at Hok
  cases hd : strValDecodeInto strValEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show strValDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply strValDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : ufWire strValSchema c'.uf := (strValDecodeC_valid hd).1
    wp_auto
    iapply HΦ
    rw [show strValDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iapply strValDecSt_own l c' huf
    iexact Hst

end proof

end EtcdGrove
end Perennial

/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RangeResponse__PbModelUnmarshal.lean`: the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`rangeRespDecodeC_valid`), so the decoded message, its sub-messages frozen (`rangeRespDecSt_dec`), is the
decoded one (`rangeRespDecC`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelDecode

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

theorem RangeResponse.PbModelUnmarshal.wp_proof
    (wp_Decode : RangeResponse.PbModelDecode.spec (GF := GF) (hG := hG)) :
    RangeResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold rangeRespAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst : rangeRespDecSt (GF := GF) l rangeRespEmpty $$ [Hl]
  · unfold rangeRespDecSt
    iexists _
    iframe Hl
    simp only [rangeRespEmpty, optHdrDec]
    isplitr
    · ipureintro; rfl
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
  wp_apply (wp_Decode l rangeRespEmpty b dq bs (W64 10000)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  rw [show uint.nat (W64 10000) = 9998 + 2 from rfl, rangeRespDecodeD_succ_succ] at Hok
  cases hd : rangeRespDecodeInto rangeRespEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show rangeRespDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply rangeRespDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : rangeRespUfValid c' := rangeRespDecodeC_valid hd
    imod (rangeRespDecSt_dec l c' huf ⊤) $$ Hst with Hst
    wp_auto
    iapply HΦ
    rw [show rangeRespDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iexact Hst

end proof

end EtcdGrove
end Perennial

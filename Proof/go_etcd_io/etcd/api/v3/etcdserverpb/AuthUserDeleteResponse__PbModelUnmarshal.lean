/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthUserDeleteResponse__PbModelUnmarshal.lean`: the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`authUserDeleteRespDecodeC_valid`), so the decoded message, its sub-messages frozen (`authUserDeleteRespDecSt_freeze`), is the
owned one.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserDeleteResponse__PbModelDecode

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

theorem AuthUserDeleteResponse.PbModelUnmarshal.wp_proof
    (wp_Decode : AuthUserDeleteResponse.PbModelDecode.spec (GF := GF) (hG := hG)) :
    AuthUserDeleteResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold authUserDeleteRespAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst : authUserDeleteRespDecSt (GF := GF) l authUserDeleteRespEmpty $$ [Hl]
  · unfold authUserDeleteRespDecSt
    iexists _
    iframe Hl
    simp only [authUserDeleteRespEmpty, optHdrDec]
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply (wp_Decode l authUserDeleteRespEmpty b dq bs (W64 10000) (by decide)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  cases hd : authUserDeleteRespDecodeInto authUserDeleteRespEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show authUserDeleteRespDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply authUserDeleteRespDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : authUserDeleteRespUfValid c' := authUserDeleteRespDecodeC_valid hd
    imod (authUserDeleteRespDecSt_freeze l c' huf ⊤) $$ Hst with Hst
    wp_auto
    iapply HΦ
    rw [show authUserDeleteRespDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iexact Hst

end proof

end EtcdGrove
end Perennial

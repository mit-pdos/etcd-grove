/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthEnableResponse__PbModelUnmarshal.lean`: the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`authEnableRespDecodeC_valid`), so the decoded message, its sub-messages frozen (`authEnableRespDecSt_freeze`), is the
owned one.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableResponse__PbModelDecode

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

theorem AuthEnableResponse.PbModelUnmarshal.wp_proof
    (wp_Decode : AuthEnableResponse.PbModelDecode.spec (GF := GF) (hG := hG)) :
    AuthEnableResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold authEnableRespAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst : authEnableRespDecSt (GF := GF) l authEnableRespEmpty $$ [Hl]
  · unfold authEnableRespDecSt
    iexists _
    iframe Hl
    simp only [authEnableRespEmpty, optHdrDec]
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply (wp_Decode l authEnableRespEmpty b dq bs (W64 10000) (by decide)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  cases hd : authEnableRespDecodeInto authEnableRespEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show authEnableRespDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply authEnableRespDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : authEnableRespUfValid c' := authEnableRespDecodeC_valid hd
    imod (authEnableRespDecSt_freeze l c' huf ⊤) $$ Hst with Hst
    wp_auto
    iapply HΦ
    rw [show authEnableRespDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iexact Hst

end proof

end EtcdGrove
end Perennial

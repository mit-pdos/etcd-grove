/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthUserAddResponse__PbModelUnmarshal.lean`: the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`authUserAddRespDecodeC_valid`), so the decoded message, its sub-messages frozen (`authUserAddRespDecSt_freeze`), is the
owned one.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddResponse__PbModelDecode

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

theorem AuthUserAddResponse.PbModelUnmarshal.wp_proof
    (wp_Decode : AuthUserAddResponse.PbModelDecode.spec (GF := GF) (hG := hG)) :
    AuthUserAddResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold authUserAddRespAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst : authUserAddRespDecSt (GF := GF) l authUserAddRespEmpty $$ [Hl]
  · unfold authUserAddRespDecSt
    iexists _
    iframe Hl
    simp only [authUserAddRespEmpty, optHdrDec]
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply (wp_Decode l authUserAddRespEmpty b dq bs (W64 10000) (by decide)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  cases hd : authUserAddRespDecodeInto authUserAddRespEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show authUserAddRespDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply authUserAddRespDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : authUserAddRespUfValid c' := authUserAddRespDecodeC_valid hd
    imod (authUserAddRespDecSt_freeze l c' huf ⊤) $$ Hst with Hst
    wp_auto
    iapply HΦ
    rw [show authUserAddRespDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iexact Hst

end proof

end EtcdGrove
end Perennial

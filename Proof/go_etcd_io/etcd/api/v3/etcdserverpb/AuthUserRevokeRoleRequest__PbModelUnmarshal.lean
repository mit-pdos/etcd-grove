/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthUserRevokeRoleRequest__PbModelUnmarshal.lean`: the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`authUserRevokeRoleReqDecodeC_uf`), so the decoded message is the owned one (`authUserRevokeRoleReqDecSt_own`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserRevokeRoleRequest__PbModelDecode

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

theorem AuthUserRevokeRoleRequest.PbModelUnmarshal.wp_proof
    (wp_Decode : AuthUserRevokeRoleRequest.PbModelDecode.spec (GF := GF) (hG := hG)) :
    AuthUserRevokeRoleRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold authUserRevokeRoleReqAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst : authUserRevokeRoleReqDecSt (GF := GF) l authUserRevokeRoleReqEmpty $$ [Hl]
  · unfold authUserRevokeRoleReqDecSt
    iexists _
    iframe Hl
    simp only [authUserRevokeRoleReqEmpty]
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply (wp_Decode l authUserRevokeRoleReqEmpty b dq bs (W64 10000)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (W64 10000 = W64 0)))] at Hok
  cases hd : authUserRevokeRoleReqDecodeInto authUserRevokeRoleReqEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show authUserRevokeRoleReqDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply authUserRevokeRoleReqDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : ufWire authUserRevokeRoleReqSchema c'.uf := (authUserRevokeRoleReqDecodeC_valid hd).1
    wp_auto
    iapply HΦ
    rw [show authUserRevokeRoleReqDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iapply authUserRevokeRoleReqDecSt_own l c' huf
    iexact Hst

end proof

end EtcdGrove
end Perennial

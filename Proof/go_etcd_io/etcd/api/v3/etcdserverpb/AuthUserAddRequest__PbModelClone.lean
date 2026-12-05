/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthUserAddRequest__PbModelClone.lean`: a new
`AuthUserAddRequest{}` (the empty content), `PbModelMergeFrom` of the receiver into it (`authUserAddReqMergeC_empty`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelMergeFrom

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

theorem AuthUserAddRequest.PbModelClone.wp_proof
    (wp_MergeFrom : AuthUserAddRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    AuthUserAddRequest.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | #Hro)
  · exfalso; exact Hif Hn
  ihave %Huf := authUserAddReqRoC_valid l c $$ Hro
  ihave Hst : authUserAddReqDecSt (GF := GF) «$r0_ptr» authUserAddReqEmpty $$ [«$r0»]
  · unfold authUserAddReqDecSt
    iexists _
    iframe «$r0»
    simp only [authUserAddReqEmpty, optUaoDec]
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl⟩
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply +noauto (wp_MergeFrom «$r0_ptr» authUserAddReqEmpty l c) $$ [Hst] as Hst
  · iframe; iright; iexact Hro
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), authUserAddReqMergeC_empty]
  imod (authUserAddReqDecSt_freeze _ c Huf ⊤) $$ Hst with Hst
  wp_auto
  iapply HΦ
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif)]
  iexists «$r0_ptr»
  isplitr
  · ipureintro; rfl
  iexact Hst

end proof

end EtcdGrove
end Perennial

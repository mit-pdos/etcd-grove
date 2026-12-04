/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthEnableRequest__PbModelClone.lean`: a new
`AuthEnableRequest{}` (the empty content), `PbModelMergeFrom` of the receiver into it (`authEnableReqMergeC_empty`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthEnableRequest__PbModelMergeFrom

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

theorem AuthEnableRequest.PbModelClone.wp_proof
    (wp_MergeFrom : AuthEnableRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    AuthEnableRequest.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | #Hro)
  · exfalso; exact Hif Hn
  ihave %Huf : ⌜ufWire authEnableReqSchema c.uf⌝ $$ [Hro]
  · iunfold authEnableReqRoC at Hro
    icases Hro with ⟨-, -, -, %H⟩
    ipureintro; exact H
  ihave Hst : authEnableReqDecSt (GF := GF) «$r0_ptr» authEnableReqEmpty $$ [«$r0»]
  · unfold authEnableReqDecSt
    iexists _
    iframe «$r0»
    simp only [authEnableReqEmpty]
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply +noauto (wp_MergeFrom «$r0_ptr» authEnableReqEmpty l c) $$ [Hst] as Hst
  · iframe; iright; iexact Hro
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), authEnableReqMergeC_empty]
  wp_auto
  iapply HΦ
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif)]
  iexists «$r0_ptr»
  isplitr
  · ipureintro; rfl
  iapply authEnableReqDecSt_own _ c Huf
  iexact Hst

end proof

end EtcdGrove
end Perennial

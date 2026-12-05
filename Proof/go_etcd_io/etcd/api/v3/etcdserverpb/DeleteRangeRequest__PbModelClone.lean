/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/DeleteRangeRequest__PbModelClone.lean`: a new
`DeleteRangeRequest{}` (the empty content), `PbModelMergeFrom` of the receiver into it (`delRangeReqMergeC_empty`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelMergeFrom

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

theorem DeleteRangeRequest.PbModelClone.wp_proof
    (wp_MergeFrom : DeleteRangeRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    DeleteRangeRequest.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | #Hro)
  · exfalso; exact Hif Hn
  ihave %Huf : ⌜ufWire delRangeReqSchema c.uf⌝ $$ [Hro]
  · iunfold delRangeReqRoC at Hro
    icases Hro with ⟨-, -, -, %H⟩
    ipureintro; exact H
  ihave Hst : delRangeReqDecSt (GF := GF) «$r0_ptr» delRangeReqEmpty $$ [«$r0»]
  · unfold delRangeReqDecSt
    iexists _
    iframe «$r0»
    simp only [delRangeReqEmpty]
    isplitr
    · iapply bytesNilOwn_nil
    isplitr
    · iapply bytesNilOwn_nil
    isplitr
    · ipureintro; exact rfl
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply +noauto (wp_MergeFrom «$r0_ptr» delRangeReqEmpty l c) $$ [Hst] as Hst
  · iframe; iright; iexact Hro
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), delRangeReqMergeC_empty]
  wp_auto
  iapply HΦ
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif)]
  iexists «$r0_ptr»
  isplitr
  · ipureintro; rfl
  iapply delRangeReqDecSt_dec _ c Huf
  iexact Hst

end proof

end EtcdGrove
end Perennial

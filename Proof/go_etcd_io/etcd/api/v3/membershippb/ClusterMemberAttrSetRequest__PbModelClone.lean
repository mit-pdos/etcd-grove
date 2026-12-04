/-
The proof of `Spec/go_etcd_io/etcd/api/v3/membershippb/ClusterMemberAttrSetRequest__PbModelClone.lean`: a new
`ClusterMemberAttrSetRequest{}` (the empty content), `PbModelMergeFrom` of the receiver into it (`clusterMemberAttrSetReqMergeC_empty`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.membershippb.ClusterMemberAttrSetRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.membershippb.ClusterMemberAttrSetRequest__PbModelMergeFrom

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
variable [package_sem : go_etcd_io.etcd.api.v3.membershippb.Assumptions]

set_option goose.wp.extras true

theorem ClusterMemberAttrSetRequest.PbModelClone.wp_proof
    (wp_MergeFrom : ClusterMemberAttrSetRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    ClusterMemberAttrSetRequest.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | #Hro)
  · exfalso; exact Hif Hn
  ihave %Huf := clusterMemberAttrSetReqRoC_valid l c $$ Hro
  ihave Hst : clusterMemberAttrSetReqDecSt (GF := GF) «$r0_ptr» clusterMemberAttrSetReqEmpty $$ [«$r0»]
  · unfold clusterMemberAttrSetReqDecSt
    iexists _
    iframe «$r0»
    simp only [clusterMemberAttrSetReqEmpty, optAttributesDec]
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply +noauto (wp_MergeFrom «$r0_ptr» clusterMemberAttrSetReqEmpty l c) $$ [Hst] as Hst
  · iframe; iright; iexact Hro
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), clusterMemberAttrSetReqMergeC_empty]
  imod (clusterMemberAttrSetReqDecSt_freeze _ c Huf ⊤) $$ Hst with Hst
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

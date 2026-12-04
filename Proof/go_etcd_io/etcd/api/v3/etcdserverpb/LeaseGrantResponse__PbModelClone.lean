/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/LeaseGrantResponse__PbModelClone.lean`: a new
`LeaseGrantResponse{}` (the empty content), `PbModelMergeFrom` of the receiver into it (`leaseGrantRespMergeC_empty`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse__PbModelMergeFrom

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

theorem LeaseGrantResponse.PbModelClone.wp_proof
    (wp_MergeFrom : LeaseGrantResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    LeaseGrantResponse.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | #Hro)
  · exfalso; exact Hif Hn
  ihave %Huf := leaseGrantRespRoC_valid l c $$ Hro
  ihave Hst : leaseGrantRespDecSt (GF := GF) «$r0_ptr» leaseGrantRespEmpty $$ [«$r0»]
  · unfold leaseGrantRespDecSt
    iexists _
    iframe «$r0»
    simp only [leaseGrantRespEmpty, optHdrDec]
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl⟩
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply +noauto (wp_MergeFrom «$r0_ptr» leaseGrantRespEmpty l c) $$ [Hst] as Hst
  · iframe; iright; iexact Hro
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), leaseGrantRespMergeC_empty]
  imod (leaseGrantRespDecSt_freeze _ c Huf ⊤) $$ Hst with Hst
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

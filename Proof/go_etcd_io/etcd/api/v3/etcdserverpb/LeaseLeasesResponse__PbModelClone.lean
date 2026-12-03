/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/LeaseLeasesResponse__PbModelClone.lean`: a new
`LeaseLeasesResponse{}` (the empty content), `PbModelMergeFrom` of the receiver into it (`leaseLeasesRespMergeC_empty`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse__PbModelMergeFrom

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

theorem LeaseLeasesResponse.PbModelClone.wp_proof
    (wp_MergeFrom : LeaseLeasesResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    LeaseLeasesResponse.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | #Hro)
  · exfalso; exact Hif Hn
  ihave %Huf := leaseLeasesRespRoC_valid l c $$ Hro
  ihave Hst : leaseLeasesRespDecSt (GF := GF) «$r0_ptr» leaseLeasesRespEmpty $$ [«$r0»]
  · unfold leaseLeasesRespDecSt
    iexists _
    iframe «$r0»
    simp only [leaseLeasesRespEmpty, optHdrDec]
    isplitr
    · ipureintro; rfl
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
  wp_apply +noauto (wp_MergeFrom «$r0_ptr» leaseLeasesRespEmpty l c) $$ [Hst] as Hst
  · iframe; iright; iexact Hro
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), leaseLeasesRespMergeC_empty]
  imod (leaseLeasesRespDecSt_freeze _ c Huf ⊤) $$ Hst with Hst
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

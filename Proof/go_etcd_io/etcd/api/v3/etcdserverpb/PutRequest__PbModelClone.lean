/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/PutRequest__PbModelClone.lean`: a new
`PutRequest{}` (the empty content), `PbModelMergeFrom` of the receiver into it (`putReqMergeC_empty`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelMergeFrom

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

theorem PutRequest.PbModelClone.wp_proof
    (wp_MergeFrom : PutRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    PutRequest.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | #Hro)
  · exfalso; exact Hif Hn
  ihave %Huf : ⌜ufWire putReqSchema c.uf⌝ $$ [Hro]
  · iunfold putReqRoC at Hro
    icases Hro with ⟨-, -, -, %H⟩
    ipureintro; exact H
  ihave Hst : putReqDecSt (GF := GF) «$r0_ptr» putReqEmpty $$ [«$r0»]
  · unfold putReqDecSt
    iexists _
    iframe «$r0»
    simp only [putReqEmpty]
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSlice_nil
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply +noauto (wp_MergeFrom «$r0_ptr» putReqEmpty l c) $$ [Hst] as Hst
  · iframe; iright; iexact Hro
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), putReqMergeC_empty]
  wp_auto
  iapply HΦ
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif)]
  iexists «$r0_ptr»
  isplitr
  · ipureintro; rfl
  iapply putReqDecSt_own _ c Huf
  iexact Hst

end proof

end EtcdGrove
end Perennial

/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/CompactionRequest__PbModelClone.lean`: a new
`CompactionRequest{}` (the empty content), `PbModelMergeFrom` of the receiver into it (`compactReqMergeC_empty`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest__PbModelMergeFrom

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

theorem CompactionRequest.PbModelClone.wp_proof
    (wp_MergeFrom : CompactionRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    CompactionRequest.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | #Hro)
  · exfalso; exact Hif Hn
  ihave %Huf : ⌜ufWire compactReqSchema c.uf⌝ $$ [Hro]
  · iunfold compactReqRoC at Hro
    icases Hro with ⟨-, -, -, %H⟩
    ipureintro; exact H
  ihave Hst : compactReqDecSt (GF := GF) «$r0_ptr» compactReqEmpty $$ [«$r0»]
  · unfold compactReqDecSt
    iexists _
    iframe «$r0»
    simp only [compactReqEmpty]
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply +noauto (wp_MergeFrom «$r0_ptr» compactReqEmpty l c) $$ [Hst] as Hst
  · iframe; iright; iexact Hro
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), compactReqMergeC_empty]
  wp_auto
  iapply HΦ
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif)]
  iexists «$r0_ptr»
  isplitr
  · ipureintro; rfl
  iapply compactReqDecSt_own _ c Huf
  iexact Hst

end proof

end EtcdGrove
end Perennial

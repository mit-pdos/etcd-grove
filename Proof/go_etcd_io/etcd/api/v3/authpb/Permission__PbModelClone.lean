/-
The proof of `Spec/go_etcd_io/etcd/api/v3/authpb/Permission__PbModelClone.lean`: a new
`Permission{}` (the empty content), `PbModelMergeFrom` of the receiver into it (`permMergeC_empty`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelClone
public import Spec.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelMergeFrom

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
variable [package_sem : go_etcd_io.etcd.api.v3.authpb.Assumptions]

set_option goose.wp.extras true

theorem Permission.PbModelClone.wp_proof
    (wp_MergeFrom : Permission.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    Permission.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | #Hro)
  · exfalso; exact Hif Hn
  ihave %Huf : ⌜ufWire permSchema c.uf⌝ $$ [Hro]
  · iunfold permRoC at Hro
    icases Hro with ⟨-, -, -, %H⟩
    ipureintro; exact H
  ihave Hst : permDecSt (GF := GF) «$r0_ptr» permEmpty $$ [«$r0»]
  · unfold permDecSt
    iexists _
    iframe «$r0»
    simp only [permEmpty]
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSlice_nil
    isplitr
    · ipureintro; exact ⟨rfl, fun _ => rfl⟩
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply +noauto (wp_MergeFrom «$r0_ptr» permEmpty l c) $$ [Hst] as Hst
  · iframe; iright; iexact Hro
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), permMergeC_empty]
  wp_auto
  iapply HΦ
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif)]
  iexists «$r0_ptr»
  isplitr
  · ipureintro; rfl
  iapply permDecSt_own _ c Huf
  iexact Hst

end proof

end EtcdGrove
end Perennial

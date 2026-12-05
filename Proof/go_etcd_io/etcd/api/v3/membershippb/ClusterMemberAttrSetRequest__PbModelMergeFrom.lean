/-
The proof of `Spec/go_etcd_io/etcd/api/v3/membershippb/ClusterMemberAttrSetRequest__PbModelMergeFrom.lean`: a non-zero
`Member_ID` of the frozen `src` stored, its `MemberAttributes` merged into the destination's (allocated empty if
nil) by `Attributes`'s `PbModelMergeFrom`, `src`'s unknown fields appended; `clusterMemberAttrSetReqMergeC`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.membershippb.ClusterMemberAttrSetRequest__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelMergeFrom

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

theorem clusterMemberAttrSetReq_attrsDecSt_nn2 (p : Loc) (h : AttrsC) :
    attrsDecSt (GF := GF) p h ⊢ ⌜p ≠ null⌝ ∗ attrsDecSt p h := by
  unfold attrsDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem ClusterMemberAttrSetRequest.PbModelMergeFrom.wp_proof
    (wp_AttrsMerge : Attributes.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    ClusterMemberAttrSetRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold clusterMemberAttrSetReqDecSt at Hst
  icases Hst with ⟨%v, Hl, Hh, %Hd, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold clusterMemberAttrSetReqDecSt
    iexists v
    iframe
    ipureintro; exact Hd
  iunfold clusterMemberAttrSetReqRoC at Hro
  icases Hro with ⟨%Hsnn, #Hsubs, #Hpb, %Huf⟩
  iunfold clusterMemberAttrSetReqSubs at Hsubs
  icases Hsubs with ⟨%sph, #HsN, #HsH, #Hsh⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨sn, _ | sh, u⟩
  all_goals rcases c with ⟨cn, _ | h0, cu⟩
  all_goals simp only [optAttributes, optAttributesDec] at Hul Huf Hd ⊢
  -- `Member_ID`
  all_goals wp_if_destruct
  all_goals try wp_auto
  -- `MemberAttributes`
  all_goals first
    | (icases Hsh with %Hsn0
       subst Hsn0
       try wp_auto)
    | (ihave %Hsnn0 : ⌜sph ≠ null⌝ $$ [Hsh]
       · iunfold attrsRoC at Hsh; icases Hsh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hsnn0, Bool.not_false]
       try wp_auto
       first
         | (icases Hh with %Hdn
            try wp_auto
            rw [Hdn]
            try wp_auto
            ihave Hh : attrsDecSt (GF := GF) «$r0_ptr» attrsEmpty $$ [«$r0»]
            · unfold attrsDecSt
              iexists _
              iframe «$r0»
              simp only [attrsEmpty]
              isplitr
              · ipureintro; rfl
              isplitr
              · iapply ownSlice_nil
              isplitr
              · iapply ownSliceCap_nil
              isplitr
              · iapply ownSlice_nil
              · iapply ownSliceCap_nil
            try wp_auto
            wp_apply (wp_AttrsMerge «$r0_ptr» attrsEmpty sph _) $$ [Hh] as Hh
            · iframe Hh; iright; iexact Hsh
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto)
         | (ihave ⟨%Hdnn, Hh⟩ := clusterMemberAttrSetReq_attrsDecSt_nn2 _ _ $$ Hh
            try wp_auto
            try simp only [decide_eq_false Hdnn]
            try wp_auto
            wp_apply (wp_AttrsMerge _ _ sph _) $$ [Hh] as Hh
            · iframe Hh; iright; iexact Hsh
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto))
  -- the unknown fields
  all_goals wp_if_destruct
  all_goals first
    | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
    | (have hu0 : u = [] := by
         apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
       subst hu0)
  -- the merged message
  all_goals
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
    unfold clusterMemberAttrSetReqDecSt clusterMemberAttrSetReqMergeC
    iexists _
    iframe Hl
    simp only [optAttributesDec, Option.getD_none, Option.getD_some, List.append_nil]
    first
      | (have hne : ¬ sn = 0 := by assumption
         simp only [hne, ↓reduceIte])
      | (simp only [show (W64 0 : w64) = 0 from rfl, ↓reduceIte])
      | (have he : sn = 0 := by assumption
         simp only [he, ↓reduceIte])
      | skip
    iframe
    try (ipureintro; simp_all)

end proof

end EtcdGrove
end Perennial

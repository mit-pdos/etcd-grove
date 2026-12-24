/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthRoleGrantPermissionRequest__PbModelMergeFrom.lean`: a non-empty
`Name` of the frozen `src` stored, its `Perm` merged into the destination's (allocated empty if
nil) by `Permission`'s `PbModelMergeFrom`, `src`'s unknown fields appended; `authRoleGrantPermissionReqMergeC`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest__PbModelMergeFrom
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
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
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]

theorem authRoleGrantPermissionReq_grPermDecSt_nn2 (p : Loc) (h : PermC) :
    permDecSt (GF := GF) p h ⊢ ⌜p ≠ null⌝ ∗ permDecSt p h := by
  unfold permDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem AuthRoleGrantPermissionRequest.PbModelMergeFrom.wp_proof
    (wp_GrPermMerge : Permission.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    AuthRoleGrantPermissionRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold authRoleGrantPermissionReqDecSt at Hst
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
    unfold authRoleGrantPermissionReqDecSt
    iexists v
    iframe
    ipureintro; exact Hd
  iunfold authRoleGrantPermissionReqRoC at Hro
  icases Hro with ⟨%Hsnn, #Hsubs, #Hpb, %Huf⟩
  iunfold authRoleGrantPermissionReqSubs at Hsubs
  icases Hsubs with ⟨%sph, #HsN, #HsH, #Hsh⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨sn, _ | sh, u⟩
  all_goals rcases c with ⟨cn, _ | h0, cu⟩
  all_goals simp only [optGrPerm, optGrPermDec] at Hul Huf Hd ⊢
  -- `Name`
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
  all_goals wp_if_destruct
  all_goals try wp_auto
  -- `Perm`
  all_goals first
    | (icases Hsh with %Hsn0
       subst Hsn0
       try wp_auto)
    | (ihave %Hsnn0 : ⌜sph ≠ null⌝ $$ [Hsh]
       · iunfold permRoC at Hsh; icases Hsh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hsnn0, Bool.not_false]
       try wp_auto
       first
         | (icases Hh with %Hdn
            try wp_auto
            rw [Hdn]
            try wp_auto
            ihave Hh : permDecSt (GF := GF) «$r0_ptr» permEmpty $$ [«$r0»]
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
            try wp_auto
            wp_apply (wp_GrPermMerge «$r0_ptr» permEmpty sph _) $$ [Hh] as Hh
            · iframe Hh; iright; iexact Hsh
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto)
         | (ihave ⟨%Hdnn, Hh⟩ := authRoleGrantPermissionReq_grPermDecSt_nn2 _ _ $$ Hh
            try wp_auto
            try simp only [decide_eq_false Hdnn]
            try wp_auto
            wp_apply (wp_GrPermMerge _ _ sph _) $$ [Hh] as Hh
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
    unfold authRoleGrantPermissionReqDecSt authRoleGrantPermissionReqMergeC
    iexists _
    iframe Hl
    simp only [optGrPermDec, Option.getD_none, Option.getD_some, List.append_nil]
    try (have hne : ¬ sn = [] := by
           have : sn.length ≠ 0 := by have := ‹sint.Z (W64 0) < sint.Z (W64 ↑sn.length)›; word
           intro h; rw [h] at this; exact this rfl
         simp only [hne, ↓reduceIte])
    try (have he : sn = [] := by
           have : sn.length = 0 := by have := ‹¬sint.Z (W64 0) < sint.Z (W64 ↑sn.length)›; word
           exact List.eq_nil_of_length_eq_zero this
         simp only [he, ↓reduceIte])
    iframe
    try (ipureintro; simp_all)

end proof

end EtcdGrove
end Perennial

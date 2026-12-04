/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthUserAddRequest__PbModelMergeFrom.lean`: a non-empty
`Name`/`Password` of the frozen `src` stored, its `Options` merged into the destination's (allocated empty if
nil) by `UserAddOptions`'s `PbModelMergeFrom`, a non-empty `HashedPassword` stored, `src`'s unknown fields
appended; `authUserAddReqMergeC`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelMergeFrom
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
public import Spec.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelMergeFrom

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

theorem authUserAddReq_uaoDecSt_nn2 (p : Loc) (h : UserAddOptsC) :
    userAddOptsDecSt (GF := GF) p h ⊢ ⌜p ≠ null⌝ ∗ userAddOptsDecSt p h := by
  unfold userAddOptsDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem AuthUserAddRequest.PbModelMergeFrom.wp_proof
    (wp_UaoMerge : UserAddOptions.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    AuthUserAddRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold authUserAddReqDecSt at Hst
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
    unfold authUserAddReqDecSt
    iexists v
    iframe
    ipureintro; exact Hd
  iunfold authUserAddReqRoC at Hro
  icases Hro with ⟨%Hsnn, #Hsubs, #Hpb, %Huf⟩
  iunfold authUserAddReqSubs at Hsubs
  icases Hsubs with ⟨%sph, #HsN, #HsW, #HsH, #HsE, #Hsh⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨sn, sw, _ | sh, se, u⟩
  all_goals rcases c with ⟨cn, cw, _ | h0, ce, cu⟩
  all_goals simp only [optUao, optUaoDec] at Hul Huf Hd ⊢
  -- `Name`, `Password`
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
  all_goals wp_if_destruct
  all_goals try wp_auto
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl1
  all_goals wp_if_destruct
  all_goals try wp_auto
  -- `Options`
  all_goals first
    | (icases Hsh with %Hsn0
       subst Hsn0
       try wp_auto)
    | (ihave %Hsnn0 : ⌜sph ≠ null⌝ $$ [Hsh]
       · iunfold userAddOptsRoC at Hsh; icases Hsh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hsnn0, Bool.not_false]
       try wp_auto
       first
         | (icases Hh with %Hdn
            try wp_auto
            rw [Hdn]
            try wp_auto
            ihave Hh : userAddOptsDecSt (GF := GF) «$r0_ptr» userAddOptsEmpty $$ [«$r0»]
            · unfold userAddOptsDecSt
              iexists _
              iframe «$r0»
              simp only [userAddOptsEmpty]
              isplitr
              · ipureintro; rfl
              isplitr
              · iapply ownSlice_nil
              · iapply ownSliceCap_nil
            try wp_auto
            wp_apply (wp_UaoMerge «$r0_ptr» userAddOptsEmpty sph _) $$ [Hh] as Hh
            · iframe Hh; iright; iexact Hsh
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto)
         | (ihave ⟨%Hdnn, Hh⟩ := authUserAddReq_uaoDecSt_nn2 _ _ $$ Hh
            try wp_auto
            try simp only [decide_eq_false Hdnn]
            try wp_auto
            wp_apply (wp_UaoMerge _ _ sph _) $$ [Hh] as Hh
            · iframe Hh; iright; iexact Hsh
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto))
  -- `HashedPassword`
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl2
  all_goals wp_if_destruct
  all_goals try wp_auto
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
    unfold authUserAddReqDecSt authUserAddReqMergeC
    iexists _
    iframe Hl
    simp only [optUaoDec, Option.getD_none, Option.getD_some, List.append_nil]
    try (have hne : ¬ sn = [] := by
           have : sn.length ≠ 0 := by word
           intro h; rw [h] at this; exact this rfl
         simp only [hne, ↓reduceIte])
    try (have he : sn = [] := by
           have : sn.length = 0 := by word
           exact List.eq_nil_of_length_eq_zero this
         simp only [he, ↓reduceIte])
    try (have hne : ¬ sw = [] := by
           have : sw.length ≠ 0 := by word
           intro h; rw [h] at this; exact this rfl
         simp only [hne, ↓reduceIte])
    try (have he : sw = [] := by
           have : sw.length = 0 := by word
           exact List.eq_nil_of_length_eq_zero this
         simp only [he, ↓reduceIte])
    try (have hne : ¬ se = [] := by
           have : se.length ≠ 0 := by word
           intro h; rw [h] at this; exact this rfl
         simp only [hne, ↓reduceIte])
    try (have he : se = [] := by
           have : se.length = 0 := by word
           exact List.eq_nil_of_length_eq_zero this
         simp only [he, ↓reduceIte])
    iframe
    try (ipureintro; simp_all)

end proof

end EtcdGrove
end Perennial

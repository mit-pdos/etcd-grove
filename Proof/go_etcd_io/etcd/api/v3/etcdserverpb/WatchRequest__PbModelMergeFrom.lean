/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/WatchRequest__PbModelMergeFrom.lean` (#37 S4.3 batch G):
`RequestOp`'s (`RequestOp__PbModelMergeFrom.lean`, batch E) without the recursion: `src`'s member merged by its
type's `PbModelMergeFrom`, in place when the destination holds the same member, else into a new wrapper and an
empty message (as `Compare`'s oneof); then `src`'s unknown fields appended.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCancelRequest__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchProgressRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchRequest
public import Proof.go_etcd_io.raft.v3.PbEncLoop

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

/-- `WatchRequest.PbModelMergeFrom.spec` at one source content. -/
abbrev watchReqMergeT (cs : WatchReqC) : Prop :=
  ∀ (l : Loc) (c : WatchReqC) (src : Loc),
  {{ watchReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ watchReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); watchReqDecSt l (if src = null then c else watchReqMergeC c cs) }}

set_option goose.wp.extras true

/-! ## The proof -/

set_option maxHeartbeats 400000000 in
theorem watchReqMerge_one
    (wp_CreateMerge : WatchCreateRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_CancelMerge : WatchCancelRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_ProgressMerge : WatchProgressRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG))
 :
    ∀ cs : WatchReqC, watchReqMergeT (GF := GF) (hG := hG) cs := by
  intro cs l c src
  rcases c with ⟨o, u⟩
  rcases cs with ⟨so, su⟩
  wp_start as ⟨Hst, Hsrc⟩
  iunfold watchReqDecSt at Hst
  icases Hst with ⟨%v, Hl, HO, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    iunfold watchReqDecSt
    iexists v
    iframe
  iunfold watchReqRoC at Hro
  icases Hro with ⟨%Hsnn, ⟨%siv, #HsR, #HsO⟩, #Hpb, %Huf⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  -- the member: the type switch on `src`'s member, then on `m`'s
  wp_join iprop(∃ v1 : etcdserverpb.WatchRequest, "Hl" ∷ l ↦ v1 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
      "HO" ∷ watchReqUDec v1.RequestUnion' (watchReqMergeC ⟨o, u⟩ ⟨so, su⟩).req ∗
      "Hu" ∷ v1.unknownFields' ↦* u ∗ "Hucap" ∷ ownSliceCap w8 v1.unknownFields' (DFrac.own 1)) at next
    with [Hl m src HO Hu Hucap] as ⟨%v1, Hl, m, src, HO, Hu, Hucap⟩
  rcases so with _ | (r' | r' | r')
  · iunfold watchReqURo at HsO
    icases HsO with %hs
    subst hs
    wp_auto
    first | wp_join_done | skip
    iexists _
    iframe Hl
    simp only [watchReqMergeC]
    iframe
  · iunfold watchReqURo at HsO
    icases HsO with ⟨%sw, %sq, %hs, #HsW, #HsQ⟩
    rcases hs with ⟨hs, hsw⟩
    subst hs
    ihave %hsq : ⌜sq ≠ null⌝ $$ [HsQ]
    · iunfold watchCreateReqRoC at HsQ
      icases HsQ with ⟨%H, -⟩
      ipureintro; exact H
    wp_auto
    simp only [decide_eq_false hsw]
    wp_auto
    rcases o with _ | (r0 | r0 | r0)
    · ihave %hiv := watchReqUDec_none_elim _ $$ HO
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.WatchCreateRequest) : IProp GF) => HZ
      ihave HQ := watchCreateReqDecSt_zero _ $$ HZ
      wp_apply (wp_CreateMerge _ watchCreateReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := watchReqUDec_create_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [watchReqMergeC, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
      iframe
    · ihave ⟨%w, %q, %hiv, HW, HQ⟩ := watchReqUDec_create_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      ihave ⟨%hq, HQ⟩ := watchCreateReqDecSt_nn _ _ $$ HQ
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      simp only [decide_eq_false hq]
      wp_auto
      wp_apply (wp_CreateMerge q r0 sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      ihave HO := watchReqUDec_create_field w q _ hw $$ [$HW $HQ]
      first | wp_join_done | skip
      iexists _
      iframe Hl
      simp only [watchReqMergeC, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
      rw [hiv]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := watchReqUDec_cancel_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.WatchCreateRequest) : IProp GF) => HZ
      ihave HQ := watchCreateReqDecSt_zero _ $$ HZ
      wp_apply (wp_CreateMerge _ watchCreateReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := watchReqUDec_create_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [watchReqMergeC, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := watchReqUDec_progress_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.WatchCreateRequest) : IProp GF) => HZ
      ihave HQ := watchCreateReqDecSt_zero _ $$ HZ
      wp_apply (wp_CreateMerge _ watchCreateReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := watchReqUDec_create_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [watchReqMergeC, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
      iframe
  · iunfold watchReqURo at HsO
    icases HsO with ⟨%sw, %sq, %hs, #HsW, #HsQ⟩
    rcases hs with ⟨hs, hsw⟩
    subst hs
    ihave %hsq : ⌜sq ≠ null⌝ $$ [HsQ]
    · iunfold watchCancelReqRoC at HsQ
      icases HsQ with ⟨%H, -⟩
      ipureintro; exact H
    wp_auto
    simp only [decide_eq_false hsw]
    wp_auto
    rcases o with _ | (r0 | r0 | r0)
    · ihave %hiv := watchReqUDec_none_elim _ $$ HO
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.WatchCancelRequest) : IProp GF) => HZ
      ihave HQ := watchCancelReqDecSt_zero _ $$ HZ
      wp_apply (wp_CancelMerge _ watchCancelReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := watchReqUDec_cancel_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [watchReqMergeC, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := watchReqUDec_create_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.WatchCancelRequest) : IProp GF) => HZ
      ihave HQ := watchCancelReqDecSt_zero _ $$ HZ
      wp_apply (wp_CancelMerge _ watchCancelReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := watchReqUDec_cancel_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [watchReqMergeC, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
      iframe
    · ihave ⟨%w, %q, %hiv, HW, HQ⟩ := watchReqUDec_cancel_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      ihave ⟨%hq, HQ⟩ := watchCancelReqDecSt_nn _ _ $$ HQ
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      simp only [decide_eq_false hq]
      wp_auto
      wp_apply (wp_CancelMerge q r0 sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      ihave HO := watchReqUDec_cancel_field w q _ hw $$ [$HW $HQ]
      first | wp_join_done | skip
      iexists _
      iframe Hl
      simp only [watchReqMergeC, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
      rw [hiv]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := watchReqUDec_progress_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.WatchCancelRequest) : IProp GF) => HZ
      ihave HQ := watchCancelReqDecSt_zero _ $$ HZ
      wp_apply (wp_CancelMerge _ watchCancelReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := watchReqUDec_cancel_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [watchReqMergeC, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
      iframe
  · iunfold watchReqURo at HsO
    icases HsO with ⟨%sw, %sq, %hs, #HsW, #HsQ⟩
    rcases hs with ⟨hs, hsw⟩
    subst hs
    ihave %hsq : ⌜sq ≠ null⌝ $$ [HsQ]
    · iunfold watchProgressReqRoC at HsQ
      icases HsQ with ⟨%H, -⟩
      ipureintro; exact H
    wp_auto
    simp only [decide_eq_false hsw]
    wp_auto
    rcases o with _ | (r0 | r0 | r0)
    · ihave %hiv := watchReqUDec_none_elim _ $$ HO
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.WatchProgressRequest) : IProp GF) => HZ
      ihave HQ := watchProgressReqDecSt_zero _ $$ HZ
      wp_apply (wp_ProgressMerge _ watchProgressReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := watchReqUDec_progress_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [watchReqMergeC, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := watchReqUDec_create_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.WatchProgressRequest) : IProp GF) => HZ
      ihave HQ := watchProgressReqDecSt_zero _ $$ HZ
      wp_apply (wp_ProgressMerge _ watchProgressReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := watchReqUDec_progress_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [watchReqMergeC, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
      iframe
    · ihave ⟨%w, %q, %hiv, -, -⟩ := watchReqUDec_cancel_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      wp_auto
      irename : («$r0_ptr» ↦ (zero_val etcdserverpb.WatchProgressRequest) : IProp GF) => HZ
      ihave HQ := watchProgressReqDecSt_zero _ $$ HZ
      wp_apply (wp_ProgressMerge _ watchProgressReqEmpty sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      try simp only
      ihave HO := watchReqUDec_progress_intro _ _ _ $$ [HQ «$r0»]
      · iframe
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [watchReqMergeC, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
      iframe
    · ihave ⟨%w, %q, %hiv, HW, HQ⟩ := watchReqUDec_progress_elim _ _ $$ HO
      rcases hiv with ⟨hiv, hw⟩
      rw [hiv]
      ihave ⟨%hq, HQ⟩ := watchProgressReqDecSt_nn _ _ $$ HQ
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      simp only [decide_eq_false hq]
      wp_auto
      wp_apply (wp_ProgressMerge q r0 sq _) $$ [HQ] as HQ
      · iframe HQ; iright; iexact HsQ
      rw [ite_eq_right_of_eq_false _ _ (eq_false hsq)]
      try wp_auto
      ihave HO := watchReqUDec_progress_field w q _ hw $$ [$HW $HQ]
      first | wp_join_done | skip
      iexists _
      iframe Hl
      simp only [watchReqMergeC, WatchReqC.createOr, WatchReqC.cancelOr, WatchReqC.progressOr]
      rw [hiv]
      iframe
  -- the unknown fields
  all_goals wp_if_destruct
  all_goals first
    | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
    | (have hu0 : su = [] := by
         apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
       subst hu0)
  all_goals
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn), watchReqDecSt_eq]
    iexists _
    iframe Hl HO
    simp only [watchReqMergeC, List.append_nil]
    iframe

theorem WatchRequest.PbModelMergeFrom.wp_proof
    (wp_CreateMerge : WatchCreateRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_CancelMerge : WatchCancelRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_ProgressMerge : WatchProgressRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    WatchRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG) :=
  fun l c src cs => watchReqMerge_one wp_CreateMerge wp_CancelMerge wp_ProgressMerge cs l c src

end proof

end EtcdGrove
end Perennial

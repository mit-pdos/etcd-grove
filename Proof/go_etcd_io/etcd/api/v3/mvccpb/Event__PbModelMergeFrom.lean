/-
The proof of `Spec/go_etcd_io/etcd/api/v3/mvccpb/Event__PbModelMergeFrom.lean` (#37 S4.3 batch G; `PutResponse`'s, the enum `Type` added): each present
sub-message of the frozen `src` merged into the destination's (allocated empty if nil) by its
`PbModelMergeFrom`, then `src`'s unknown fields appended; `eventMergeC`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.mvccpb.Event__PbModelMergeFrom
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelMergeFrom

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

/-- The merged type: `src`'s if non-zero. -/
theorem event_mty1 (s c v : w32) (hv : v = s) (h : ¬ s = W32 0) : v = (if s = 0 then c else s) := by
  have : (W32 0 : w32) = 0 := rfl
  rw [if_neg (fun e => h (e.trans this.symm))]; exact hv

/-- The merged type: the destination's if `src`'s is zero. -/
theorem event_mty0 (c v : w32) (hv : v = c) : v = (if (W32 0 : w32) = 0 then c else W32 0) := by
  rw [if_pos (show (W32 0 : w32) = 0 from rfl)]; exact hv

theorem kvDecSt_nn2 (p : Loc) (k : KvC) : kvDecSt (GF := GF) p k ⊢ ⌜p ≠ null⌝ ∗ kvDecSt p k := by
  unfold kvDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem mvccpb.Event.PbModelMergeFrom.wp_proof
    (wp_KvMerge : mvccpb.KeyValue.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    mvccpb.Event.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold eventDecSt at Hst
  icases Hst with ⟨%v, Hl, %Hty, Hh, Hk, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold eventDecSt
    iexists v
    iframe
    try (ipureintro; exact Hty)
  iunfold eventRoC at Hro
  icases Hro with ⟨%Hsnn, #Hsubs, #Hpb, %Huf⟩
  iunfold eventSubs at Hsubs
  icases Hsubs with ⟨%sph, %spk, #HsT, #HsH, #HsP, #Hsh, #Hsk⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨st, _ | sh, _ | sk, u⟩
  all_goals rcases c with ⟨t0, _ | h0, _ | k0, cu⟩
  all_goals simp only [optKv, optKv, optKvDec, optKvDec] at Hul Huf Hty ⊢
  -- `Type`
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals try wp_auto
  -- `Kv`
  all_goals first
    | (icases Hsh with %Hsn0
       subst Hsn0
       try wp_auto)
    | (ihave %Hsnn0 : ⌜sph ≠ null⌝ $$ [Hsh]
       · iunfold kvRoC at Hsh; icases Hsh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hsnn0, Bool.not_false]
       try wp_auto
       first
         | (icases Hh with %Hdn
            try wp_auto
            rw [Hdn]
            try wp_auto
            ihave Hh : kvDecSt (GF := GF) «$r0_ptr» kvEmpty $$ [«$r0»]
            · unfold kvDecSt
              iexists _
              iframe «$r0»
              simp only [kvEmpty]
              isplitr
              · iapply ownSlice_nil
              isplitr
              · iapply ownSlice_nil
              isplitr
              · ipureintro; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
              isplitr
              · iapply ownSlice_nil
              isplitr
              · iapply ownSliceCap_nil
              · iapply ownSliceCap_nil
            try wp_auto
            wp_apply (wp_KvMerge «$r0_ptr» kvEmpty sph _) $$ [Hh] as Hh
            · iframe Hh; iright; iexact Hsh
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto)
         | (ihave ⟨%Hdnn, Hh⟩ := kvDecSt_nn2 _ _ $$ Hh
            try wp_auto
            try simp only [decide_eq_false Hdnn]
            try wp_auto
            wp_apply (wp_KvMerge _ _ sph _) $$ [Hh] as Hh
            · iframe Hh; iright; iexact Hsh
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto))
  -- `PrevKv`
  all_goals first
    | (icases Hsk with %Hsn0
       subst Hsn0
       try wp_auto)
    | (ihave %Hsnn0 : ⌜spk ≠ null⌝ $$ [Hsk]
       · iunfold kvRoC at Hsk; icases Hsk with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hsnn0, Bool.not_false]
       try wp_auto
       first
         | (icases Hk with %Hdn
            try wp_auto
            rw [Hdn]
            try wp_auto
            ihave Hk : kvDecSt (GF := GF) «$r0_ptr» kvEmpty $$ [«$r0»]
            · unfold kvDecSt
              iexists _
              iframe «$r0»
              simp only [kvEmpty]
              isplitr
              · iapply ownSlice_nil
              isplitr
              · iapply ownSlice_nil
              isplitr
              · ipureintro; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
              isplitr
              · iapply ownSlice_nil
              isplitr
              · iapply ownSliceCap_nil
              · iapply ownSliceCap_nil
            try wp_auto
            wp_apply (wp_KvMerge «$r0_ptr» kvEmpty spk _) $$ [Hk] as Hk
            · iframe Hk; iright; iexact Hsk
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto)
         | (ihave ⟨%Hdnn, Hk⟩ := kvDecSt_nn2 _ _ $$ Hk
            try wp_auto
            try simp only [decide_eq_false Hdnn]
            try wp_auto
            wp_apply (wp_KvMerge _ _ spk _) $$ [Hk] as Hk
            · iframe Hk; iright; iexact Hsk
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
    unfold eventDecSt eventMergeC
    iexists _
    iframe Hl
    simp only [optKvDec, optKvDec, Option.getD_none, Option.getD_some, List.append_nil]
    iframe
    try (ipureintro
         first
           | exact event_mty1 _ _ _ rfl (by assumption)
           | exact event_mty0 _ _ Hty)

end proof

end EtcdGrove
end Perennial

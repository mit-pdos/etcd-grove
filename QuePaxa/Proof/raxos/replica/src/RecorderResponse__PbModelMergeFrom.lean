/-
The proof of `QuePaxa/Spec/raxos/replica/src/RecorderResponse__PbModelMergeFrom.lean` (#37 S4 QuePaxa, pb37-h-qpx3; `mvccpb.Event`'s, `S` in place of the enum and the flag `ClientBatchesNotFound` added): each present
sub-message of the frozen `src` merged into the destination's (allocated empty if nil) by its
`PbModelMergeFrom`, then `src`'s unknown fields appended; `qpRrMergeC`.
-/
module

public import QuePaxa.Spec.raxos.replica.src.RecorderResponse__PbModelMergeFrom
public import QuePaxa.Spec.raxos.replica.src.RecorderResponse_Proposal__PbModelMergeFrom

@[expose] public section

-- Build speed: the unused-variables linter cost 0.5s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb QpxPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.replica.src.Assumptions]

/-- The merged `S`: `src`'s if non-zero. -/
theorem qpRr_mty1 (s c v : w64) (hv : v = s) (h : ¬ s = W64 0) : v = (if s = 0 then c else s) := by
  have : (W64 0 : w64) = 0 := rfl
  rw [if_neg (fun e => h (e.trans this.symm))]; exact hv

/-- The merged `S`: the destination's if `src`'s is zero. -/
theorem qpRr_mty0 (c v : w64) (hv : v = c) : v = (if (W64 0 : w64) = 0 then c else W64 0) := by
  rw [if_pos (show (W64 0 : w64) = 0 from rfl)]; exact hv

theorem qpRrPropDecSt_nn2 (p : Loc) (k : QpRrPropC) : qpRrPropDecSt (GF := GF) p k ⊢ ⌜p ≠ null⌝ ∗ qpRrPropDecSt p k := by
  unfold qpRrPropDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem QpxRecorderResponse.PbModelMergeFrom.wp_proof
    (wp_PropMerge : QpxRecorderResponse_Proposal.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    QpxRecorderResponse.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold qpRrDecSt at Hst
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
    unfold qpRrDecSt
    iexists v
    iframe
    try (ipureintro; exact Hty)
  iunfold qpRrRoC at Hro
  icases Hro with ⟨%Hsnn, #Hsubs, #Hpb, %Huf⟩
  iunfold qpRrSubs at Hsubs
  icases Hsubs with ⟨%sph, %spk, #HsT, #HsH, #HsP, #HsB, #Hsh, #Hsk⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨st, _ | sh, _ | sk, sb, u⟩
  all_goals rcases c with ⟨t0, _ | h0, _ | k0, b0, cu⟩
  all_goals simp only [optQpRrProp, optQpRrProp, optQpRrPropDec, optQpRrPropDec] at Hul Huf Hty ⊢
  -- `S`
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals try wp_auto
  -- `F`
  all_goals first
    | (icases Hsh with %Hsn0
       subst Hsn0
       try wp_auto)
    | (ihave %Hsnn0 : ⌜sph ≠ null⌝ $$ [Hsh]
       · iunfold qpRrPropRoC at Hsh; icases Hsh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hsnn0, Bool.not_false]
       try wp_auto
       first
         | (icases Hh with %Hdn
            try wp_auto
            rw [Hdn]
            try wp_auto
            ihave Hh : qpRrPropDecSt (GF := GF) «$r0_ptr» qpRrPropEmpty $$ [«$r0»]
            · unfold qpRrPropDecSt
              iexists _
              iframe «$r0»
              simp only [qpRrPropEmpty]
              isplitr
              · ipureintro; exact ⟨rfl, rfl, rfl⟩
              isplitr
              · iapply ownSlice_nil
              isplitr
              · iapply ownSliceCap_nil
              isplitr
              · iapply ownSlice_nil
              · iapply ownSliceCap_nil
            try wp_auto
            wp_apply (wp_PropMerge «$r0_ptr» qpRrPropEmpty sph _) $$ [Hh] as Hh
            · iframe Hh; iright; iexact Hsh
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto)
         | (ihave ⟨%Hdnn, Hh⟩ := qpRrPropDecSt_nn2 _ _ $$ Hh
            try wp_auto
            try simp only [decide_eq_false Hdnn]
            try wp_auto
            wp_apply (wp_PropMerge _ _ sph _) $$ [Hh] as Hh
            · iframe Hh; iright; iexact Hsh
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto))
  -- `M`
  all_goals first
    | (icases Hsk with %Hsn0
       subst Hsn0
       try wp_auto)
    | (ihave %Hsnn0 : ⌜spk ≠ null⌝ $$ [Hsk]
       · iunfold qpRrPropRoC at Hsk; icases Hsk with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hsnn0, Bool.not_false]
       try wp_auto
       first
         | (icases Hk with %Hdn
            try wp_auto
            rw [Hdn]
            try wp_auto
            ihave Hk : qpRrPropDecSt (GF := GF) «$r0_ptr» qpRrPropEmpty $$ [«$r0»]
            · unfold qpRrPropDecSt
              iexists _
              iframe «$r0»
              simp only [qpRrPropEmpty]
              isplitr
              · ipureintro; exact ⟨rfl, rfl, rfl⟩
              isplitr
              · iapply ownSlice_nil
              isplitr
              · iapply ownSliceCap_nil
              isplitr
              · iapply ownSlice_nil
              · iapply ownSliceCap_nil
            try wp_auto
            wp_apply (wp_PropMerge «$r0_ptr» qpRrPropEmpty spk _) $$ [Hk] as Hk
            · iframe Hk; iright; iexact Hsk
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto)
         | (ihave ⟨%Hdnn, Hk⟩ := qpRrPropDecSt_nn2 _ _ $$ Hk
            try wp_auto
            try simp only [decide_eq_false Hdnn]
            try wp_auto
            wp_apply (wp_PropMerge _ _ spk _) $$ [Hk] as Hk
            · iframe Hk; iright; iexact Hsk
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto))
  -- `ClientBatchesNotFound`
  all_goals try wp_auto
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
    unfold qpRrDecSt qpRrMergeC
    iexists _
    iframe Hl
    simp only [optQpRrPropDec, optQpRrPropDec, Option.getD_none, Option.getD_some, List.append_nil]
    iframe
    try (ipureintro
         refine ⟨?_, ?_⟩
         · first
             | exact qpRr_mty1 _ _ _ rfl (by assumption)
             | exact qpRr_mty0 _ _ Hty.1
         · first
             | (subst_vars; rfl)
             | (simp_all; done)
             | skip)

end proof

end EtcdGrove
end Perennial

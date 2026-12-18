/-
The proof of `QuePaxa/Spec/raxos/replica/src/ProposerMessage__PbModelMergeFrom.lean` (#37 S4 QuePaxa, pb37-h-qpx5; `RecorderResponse`'s with
`Decisions`' elements): each non-zero `int64` of the frozen `src` copied, its `Proposal` (if present) merged into the
destination's (allocated empty if nil) by its `PbModelMergeFrom`, then a range loop over `src`'s `DecidedSlots`, each
cloned (`qpPmSlotMergeC_empty`) and appended (the content so far `qpPmMergeAt`), then `src`'s unknown fields
appended; `qpPmMergeC`.
-/
module

public import QuePaxa.Spec.raxos.replica.src.ProposerMessage__PbModelMergeFrom
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_Proposal__PbModelMergeFrom
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_DecidedSlot__PbModelMergeFrom
public import Proof.go_etcd_io.raft.v3.PbEncLoop

@[expose] public section

-- Build speed: the unused-variables linter cost 0.9s of this module's CPU (2026-12-18; notes/STATUS.md,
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
theorem qpPm_mty1 (s c v : w64) (hv : v = s) (h : ¬ s = W64 0) : v = (if s = 0 then c else s) := by
  have : (W64 0 : w64) = 0 := rfl
  rw [if_neg (fun e => h (e.trans this.symm))]; exact hv

/-- The merged `S`: the destination's if `src`'s is zero. -/
theorem qpPm_mty0 (c v : w64) (hv : v = c) : v = (if (W64 0 : w64) = 0 then c else W64 0) := by
  rw [if_pos (show (W64 0 : w64) = 0 from rfl)]; exact hv

theorem qpPmPropDecSt_nn2 (p : Loc) (k : QpPmPropC) : qpPmPropDecSt (GF := GF) p k ⊢ ⌜p ≠ null⌝ ∗ qpPmPropDecSt p k := by
  unfold qpPmPropDecSt
  iintro ⟨%v, Hl, Hr⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hn⟩
  isplitr
  · ipureintro; exact Hn
  iexists v; iframe

/-- The content while the elements are appended: the scalars and the `Proposal` merged, `c`'s elements with the
first `j` of `src`'s, `c`'s unknown fields. -/
def qpPmMergeAt (c cs : QpPmC) (j : Nat) : QpPmC :=
  ⟨(qpPmMergeC c cs).sender, (qpPmMergeC c cs).index, (qpPmMergeC c cs).p, (qpPmMergeC c cs).s,
    c.slots ++ cs.slots.take j, c.uf⟩

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem QpxProposerMessage.PbModelMergeFrom.wp_proof
    (wp_PropMerge : QpxProposerMessage_Proposal.PbModelMergeFrom.spec (GF := GF) (hG := hG))
    (wp_SlotMerge : QpxProposerMessage_DecidedSlot.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    QpxProposerMessage.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold qpPmDecSt at Hst
  icases Hst with ⟨%v, Hl, %Hty, Hh, Hks, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold qpPmDecSt
    iexists v
    iframe
    try (ipureintro; exact Hty)
  iunfold qpPmRoC at Hro
  icases Hro with ⟨%Hsnn, #Hsubs, #Hpb, %Huf⟩
  iunfold qpPmSubs at Hsubs
  icases Hsubs with ⟨%sph, %sss, %sps, #HsT, #HsI, #HsH, #HsS, #HsP, #HsSS, #Hsh, #Hsk⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hssl := ownSlice_len _ _ _ $$ HsSS
  ihave %Hsll := BigSepL2.bigSepL2_length $$ Hsk
  simp only [decide_eq_false Hsnn]
  wp_auto
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  obtain ⟨rcs, hrcs⟩ : ∃ rcs, rcs = cs := ⟨cs, rfl⟩
  rcases cs with ⟨st, si, _ | sh, ss, sks, u⟩
  all_goals rcases c with ⟨t0, i0, _ | h0, s0, cks, cu⟩
  all_goals simp only [optQpPmProp, optQpPmPropDec] at Hul Huf Hty Hsll ⊢
  -- `Sender`
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals try wp_auto
  -- `Index`
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals try wp_auto
  -- `P`
  all_goals first
    | (icases Hsh with %Hsn0
       subst Hsn0
       try wp_auto)
    | (ihave %Hsnn0 : ⌜sph ≠ null⌝ $$ [Hsh]
       · iunfold qpPmPropRoC at Hsh; icases Hsh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hsnn0, Bool.not_false]
       try wp_auto
       first
         | (icases Hh with %Hdn
            try wp_auto
            rw [Hdn]
            try wp_auto
            ihave Hh : qpPmPropDecSt (GF := GF) «$r0_ptr» qpPmPropEmpty $$ [«$r0»]
            · unfold qpPmPropDecSt
              iexists _
              iframe «$r0»
              simp only [qpPmPropEmpty]
              isplitr
              · ipureintro; exact ⟨rfl, rfl, rfl⟩
              isplitr
              · iapply ownSlice_nil
              isplitr
              · iapply ownSliceCap_nil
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
            try wp_auto
            wp_apply (wp_PropMerge «$r0_ptr» qpPmPropEmpty sph _) $$ [Hh] as Hh
            · iframe Hh; iright; iexact Hsh
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto)
         | (ihave ⟨%Hdnn, Hh⟩ := qpPmPropDecSt_nn2 _ _ $$ Hh
            try wp_auto
            try simp only [decide_eq_false Hdnn]
            try wp_auto
            wp_apply (wp_PropMerge _ _ sph _) $$ [Hh] as Hh
            · iframe Hh; iright; iexact Hsh
            rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn0)] at *
            try wp_auto))
  -- `S`
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals try wp_auto
  -- the content so far
  all_goals
    ihave Hst : qpPmDecSt (GF := GF) l (qpPmMergeAt rc rcs 0) $$ [Hl Hh Hks Hu Hucap]
    · subst hrc hrcs
      unfold qpPmDecSt qpPmMergeAt qpPmMergeC
      iexists _
      iframe Hl
      simp only [optQpPmPropDec, Option.getD_none, Option.getD_some, List.take_zero, List.append_nil]
      iframe
      try (ipureintro
           refine ⟨?_, ?_, ?_⟩
           all_goals first
             | exact qpPm_mty1 _ _ _ rfl (by assumption)
             | exact qpPm_mty0 _ _ Hty.1
             | exact qpPm_mty0 _ _ Hty.2.1
             | exact qpPm_mty0 _ _ Hty.2.2
             | (simp_all; done))
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "e" ∷ e_ptr ↦ ev ∗
        "Hst" ∷ qpPmDecSt (GF := GF) l (qpPmMergeAt rc rcs j) ∗
        "%Hj" ∷ ⌜j ≤ sks.length⌝ : IProp GF) $$ [i e Hst]
    · iexists 0, _
      iframe
      ipureintro; omega
    wp_for HI
    by_cases hj : j < sks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j sss.len Hssl.2 (by omega)
      try simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, sps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, sks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpPmSlotRoC (GF := GF) a b) hp hen $$ Hsk
      ihave %Hpn : ⌜p ≠ null⌝ $$ [Hx]
      · iunfold qpPmSlotRoC at Hx; icases Hx with ⟨%H, -⟩; ipureintro; exact H
      wp_apply (wp_load_slice_index (V := Loc) sss (sint.Z (W64 (j : Int))) sps DFrac.discard p h0) as -
      · isplitr
        · iexact HsSS
        ipureintro; rw [hsj]; exact hp
      try wp_auto
      ihave Hcs : qpPmSlotDecSt (GF := GF) «$r0_ptr» qpPmSlotEmpty $$ [«$r0»]
      · unfold qpPmSlotDecSt
        iexists _
        iframe «$r0»
        simp only [qpPmSlotEmpty]
        isplitr
        · ipureintro; exact ⟨rfl, rfl⟩
        isplitr
        · iapply ownSlice_nil
        isplitr
        · iapply ownSliceCap_nil
        isplitr
        · iapply ownSlice_nil
        · iapply ownSliceCap_nil
      try wp_auto
      wp_apply (wp_SlotMerge «$r0_ptr» qpPmSlotEmpty p en) $$ [Hcs] as Hcs
      · iframe Hcs; iright; iexact Hx
      rw [ite_eq_right_of_eq_false _ _ (eq_false Hpn), qpPmSlotMergeC_empty]
      try wp_auto
      iunfold qpPmDecSt at Hst
      icases Hst with ⟨%v1, Hl, %Hty1, Hh, ⟨%ps, Hps, Hpscap, Hbig⟩, Hu, Hucap⟩
      try wp_auto
      wp_apply (wp_slice_literal_nonnull (V := Loc) [«$r0_ptr»])
      isplitr
      · ipureintro; rfl
      iintro %pl %Hpl ⟨Hsl, Hslc⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hps $Hpscap $Hsl] as %ns ⟨Hps, Hpscap, -⟩
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), p
      rw [hw]
      iframe
      have hrk : rcs.slots = sks := by subst hrcs; rfl
      isplitl
      · unfold qpPmDecSt
        iexists _
        iframe Hl
        simp only [qpPmMergeAt]
        iframe Hh Hu Hucap
        isplitr
        · ipureintro; exact Hty1
        iexists (ps ++ [«$r0_ptr»])
        iframe Hps Hpscap
        rw [hrk, List.take_add_one, hen]
        simp only [Option.toList_some, ← List.append_assoc]
        iapply BigSepL2.bigSepL2_snoc.2
        iframe
      ipureintro; omega
    · have hc := rangeIdx_end j sss.len Hssl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = sks.length := by omega
      subst hjl
      iunfold qpPmDecSt at Hst
      icases Hst with ⟨%v1, Hl, %Hty1, Hh, Hks, Hu, Hucap⟩
      try wp_auto
      -- the unknown fields
      wp_if_destruct
      all_goals first
        | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
        | (have hu0 : u = [] := by
             apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
           subst hu0)
      all_goals
        try wp_auto
        iapply HΦ
        rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
        subst hrc hrcs
        unfold qpPmDecSt
        iexists _
        iframe Hl
        simp only [qpPmMergeAt, qpPmMergeC, List.take_length, List.append_nil] at Hty1 ⊢
        iframe
        try (ipureintro; exact Hty1)

end proof

end EtcdGrove
end Perennial

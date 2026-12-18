/-
The proof of `Net/Spec/models_lab/pbcodec/ValidUTF8.lean`: the loop keeps `utf8Valid bs` the validity of
the bytes from `i` on (`utf8Valid_drop_*`, one step per lead byte).
-/
module

public import Net.Spec.models_lab.pbcodec.ValidUTF8
public import Net.Spec.models_lab.pbcodec.cont

@[expose] public section

-- Build speed: the unused-variables linter cost 0.6s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.iris.style.nameCheck false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.pbcodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true




set_option hygiene false in
/-- `word`, with the byte's name `hyb` (a dependent index) out of the way. -/
local macro "wd" : tactic =>
  `(tactic| ((try clear H3); (try clear H4); (try clear Hbad); (try clear Hshort); (try clear H2); (try clear hyb); (try clear hy1); (try clear hy2); (try clear hy3); (try clear hcx); (try clear hcx3); word_core))

set_option hygiene false in
/-- `word` with every byte index's bound out of the way too (for facts about the bytes' values). -/
local macro "wg" : tactic =>
  `(tactic| ((try clear H3); (try clear H4); (try clear Hbad); (try clear Hshort); (try clear H2); (try clear hyb); (try clear hy1); (try clear hy2); (try clear hy3); (try clear hcx); (try clear hcx3); (try clear hi1); (try clear hi2); (try clear hi3); (try clear hil); word_core))

set_option maxHeartbeats 1600000 in
theorem ValidUTF8.wp_proof (wp_cont : cont.spec (GF := GF) (hG := hG)) :
    ValidUTF8.spec (GF := GF) (hG := hG) := by
  intro b dq bs
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  wp_auto
  have hbl : bs.length < 2 ^ 63 := by have := Hlen.1; have := Hwf; word
  ihave HI : (∃ (iw : w64), "i" ∷ i_ptr ↦ iw ∗
      "%Hi" ∷ ⌜uint.nat iw ≤ bs.length ∧ utf8Valid bs = utf8Valid (bs.drop (uint.nat iw))⌝ : IProp GF)
      $$ [i]
  · iexists (W64 0)
    iframe
    ipureintro
    exact ⟨by word, by simp⟩
  wp_for HI
  obtain ⟨Hile, Hv⟩ := Hi
  wp_if_destruct
  · have hil : uint.nat iw < bs.length := by rw [Hlen.1]; word
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word⟩)]
    wp_apply wp_load_slice_index b (sint.Z iw) bs dq (bs[uint.nat iw]'hil) (by word) $$ [Hb] as Hb
    · iframe; ipureintro
      have : (sint.Z iw).toNat = uint.nat iw := by word
      rw [this]; simp
    obtain ⟨yb, hyb⟩ : ∃ yb, bs[uint.nat iw]'hil = yb := ⟨_, rfl⟩
    rw [hyb]
    have hlenN : bs.length = uint.nat b.len := by have := Hlen.1; have := Hlen.2; wd
    -- the next bytes' loads and the next `i`
    have hidx : ∀ k : Nat, k < 4 → uint.nat iw + k < bs.length →
        sint.Z (iw + W64 (k : Int)) = ((uint.nat iw + k : Nat) : Int) := by
      intro k hk hlt; wd
    wp_if_destruct
    · -- ASCII
      have hc : yb.toNat < 0x80 := by wd
      wp_for_post
      iframe
      iexists (iw + W64 1)
      iframe
      ipureintro
      have hi1 : uint.nat (iw + W64 1) = uint.nat iw + 1 := by wd
      refine ⟨by omega, ?_⟩
      rw [hi1, Hv, utf8Valid_drop_ascii bs _ hil (by rw [hyb]; exact hc)]
    have hc0 : ¬ yb.toNat < 0x80 := by wd
    wp_if_destruct
    · -- below 0xc2
      wp_for_post
      rw [← show utf8Valid bs = false by
        rw [Hv, utf8Valid_drop_bad bs _ hil (by rw [hyb]; exact hc0) (by rw [hyb]; left;wd)]]
      iapply HΦ
      iframe
    have hc194 : ¬ yb.toNat < 0xc2 := by wd
    wp_if_destruct
    · -- above 0xf4
      wp_for_post
      rw [← show utf8Valid bs = false by
        rw [Hv, utf8Valid_drop_bad bs _ hil (by rw [hyb]; exact hc0) (by rw [hyb]; right;wd)]]
      iapply HΦ
      iframe
    have hc244 : ¬ yb.toNat > 0xf4 := by wd
    have hc1 : ¬ (yb.toNat < 0xc2 ∨ yb.toNat > 0xf4) := by
      intro h; rcases h with h | h
      · exact hc194 h
      · exact hc244 h
    wp_if_destruct
    · -- a two-byte lead
      have hc2 : yb.toNat < 0xe0 := by wd
      have H2 := utf8Valid_drop_two bs _ hil (by rw [hyb]; exact hc0) (by rw [hyb]; exact hc1)
        (by rw [hyb]; exact hc2)
      wp_if_destruct
      · wp_for_post
        rw [← show utf8Valid bs = false by
          rw [Hv, H2, dif_neg (by wd)]]
        iapply HΦ
        iframe
      have hi1 : uint.nat iw + 1 < bs.length := by wd
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by wd, by wd⟩)]
      wp_apply wp_load_slice_index b (sint.Z (iw + W64 1)) bs dq (bs[uint.nat iw + 1]'hi1) (by wd)
        $$ [Hb] as Hb
      · iframe; ipureintro
        have : (sint.Z (iw + W64 1)).toNat = uint.nat iw + 1 := by wd
        rw [this]; simp
      wp_apply wp_cont
      cases hcx : utf8Cont (bs[uint.nat iw + 1]'hi1)
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          rw [Hv, H2, dif_pos hi1, hcx]]
        iapply HΦ
        iframe
      · (try wp_auto)
        wp_for_post
        iframe
        iexists (iw + W64 2)
        iframe
        ipureintro
        have hi2 : uint.nat (iw + W64 2) = uint.nat iw + 2 := by wd
        refine ⟨by omega, ?_⟩
        rw [hi2, Hv, H2, dif_pos hi1, hcx]
    have hc2 : ¬ yb.toNat < 0xe0 := by wd
    -- `bs[i+1]`'s bounds, then the three- or four-byte cases
    have H3 : yb.toNat < 0xf0 → utf8Valid (bs.drop (uint.nat iw)) = _ := fun h =>
      utf8Valid_drop_three bs _ hil (by rw [hyb]; exact hc0) (by rw [hyb]; exact hc1)
        (by rw [hyb]; exact hc2) (by rw [hyb]; exact h)
    have H4 : ¬ yb.toNat < 0xf0 → utf8Valid (bs.drop (uint.nat iw)) = _ := fun h =>
      utf8Valid_drop_four bs _ hil (by rw [hyb]; exact hc0) (by rw [hyb]; exact hc1)
        (by rw [hyb]; exact hc2) (by rw [hyb]; exact h)
    rw [hyb] at H3 H4
    have Hshort : ¬ uint.nat iw + 1 < bs.length → utf8Valid bs = false := by
      intro h1
      rw [Hv]
      by_cases h240 : yb.toNat < 0xf0
      · rw [H3 h240, dif_neg h1]
      · rw [H4 h240, dif_neg h1]
    have Hbad : ∀ (h1 : uint.nat iw + 1 < bs.length) (y : w8), bs[uint.nat iw + 1] = y →
        (y.toNat < utf8Lo yb ∨ y.toNat > utf8Hi yb) →
        utf8Valid bs = false := by
      intro h1 y hy hb
      subst hy
      rw [Hv]
      by_cases h240 : yb.toNat < 0xf0
      · rw [H3 h240, dif_pos h1, if_pos hb]
      · rw [H4 h240, dif_pos h1, if_pos hb]
    wp_if_destruct
    · wp_if_destruct
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          exact Hshort (by wd)]
        iapply HΦ
        iframe

      have hi1 : uint.nat iw + 1 < bs.length := by wd
      (try wp_auto)
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by wd, by wd⟩)]
      wp_apply wp_load_slice_index b (sint.Z (iw + W64 1)) bs dq (bs[uint.nat iw + 1]'hi1) (by wd)
        $$ [Hb] as Hb
      · iframe; ipureintro
        have : (sint.Z (iw + W64 1)).toNat = uint.nat iw + 1 := by wd
        rw [this]; simp
      obtain ⟨y1, hy1⟩ : ∃ y, bs[uint.nat iw + 1]'hi1 = y := ⟨_, rfl⟩
      rw [hy1]
      wp_if_destruct
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          exact Hbad hi1 y1 hy1 (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg)]
        iapply HΦ
        iframe

      (try wp_auto)
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by wd, by wd⟩)]
      wp_apply wp_load_slice_index b (sint.Z (iw + W64 1)) bs dq (bs[uint.nat iw + 1]'hi1) (by wd)
        $$ [Hb] as Hb
      · iframe; ipureintro
        have : (sint.Z (iw + W64 1)).toNat = uint.nat iw + 1 := by wd
        rw [this]; simp
      rw [hy1]
      wp_if_destruct
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          exact Hbad hi1 y1 hy1 (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg)]
        iapply HΦ
        iframe

      wp_if_destruct
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          rw [Hv, H3 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg), dif_neg (by wd)]]
        iapply HΦ
        iframe

      have hi2 : uint.nat iw + 2 < bs.length := by wd
      (try wp_auto)
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by wd, by wd⟩)]
      wp_apply wp_load_slice_index b (sint.Z (iw + W64 2)) bs dq (bs[uint.nat iw + 2]'hi2) (by wd)
        $$ [Hb] as Hb
      · iframe; ipureintro
        have : (sint.Z (iw + W64 2)).toNat = uint.nat iw + 2 := by wd
        rw [this]; simp
      obtain ⟨y2, hy2⟩ : ∃ y, bs[uint.nat iw + 2]'hi2 = y := ⟨_, rfl⟩
      rw [hy2]
      wp_apply wp_cont
      cases hcx : utf8Cont y2
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          rw [Hv, H3 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg), dif_pos hi2, hy2, hcx]; try rfl]
        iapply HΦ
        iframe

      · (try wp_auto)
        wp_for_post
        iframe
        iexists (iw + W64 3)
        iframe
        ipureintro
        refine ⟨by wd, ?_⟩
        rw [show uint.nat (iw + W64 3) = uint.nat iw + 3 by wd, Hv, H3 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg),
          dif_pos hi2, hy2, hcx]
        try rfl

    wp_if_destruct
    · wp_if_destruct
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          exact Hshort (by wd)]
        iapply HΦ
        iframe

      have hi1 : uint.nat iw + 1 < bs.length := by wd
      (try wp_auto)
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by wd, by wd⟩)]
      wp_apply wp_load_slice_index b (sint.Z (iw + W64 1)) bs dq (bs[uint.nat iw + 1]'hi1) (by wd)
        $$ [Hb] as Hb
      · iframe; ipureintro
        have : (sint.Z (iw + W64 1)).toNat = uint.nat iw + 1 := by wd
        rw [this]; simp
      obtain ⟨y1, hy1⟩ : ∃ y, bs[uint.nat iw + 1]'hi1 = y := ⟨_, rfl⟩
      rw [hy1]
      wp_if_destruct
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          exact Hbad hi1 y1 hy1 (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg)]
        iapply HΦ
        iframe

      (try wp_auto)
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by wd, by wd⟩)]
      wp_apply wp_load_slice_index b (sint.Z (iw + W64 1)) bs dq (bs[uint.nat iw + 1]'hi1) (by wd)
        $$ [Hb] as Hb
      · iframe; ipureintro
        have : (sint.Z (iw + W64 1)).toNat = uint.nat iw + 1 := by wd
        rw [this]; simp
      rw [hy1]
      wp_if_destruct
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          exact Hbad hi1 y1 hy1 (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg)]
        iapply HΦ
        iframe

      wp_if_destruct
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          rw [Hv, H3 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg), dif_neg (by wd)]]
        iapply HΦ
        iframe

      have hi2 : uint.nat iw + 2 < bs.length := by wd
      (try wp_auto)
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by wd, by wd⟩)]
      wp_apply wp_load_slice_index b (sint.Z (iw + W64 2)) bs dq (bs[uint.nat iw + 2]'hi2) (by wd)
        $$ [Hb] as Hb
      · iframe; ipureintro
        have : (sint.Z (iw + W64 2)).toNat = uint.nat iw + 2 := by wd
        rw [this]; simp
      obtain ⟨y2, hy2⟩ : ∃ y, bs[uint.nat iw + 2]'hi2 = y := ⟨_, rfl⟩
      rw [hy2]
      wp_apply wp_cont
      cases hcx : utf8Cont y2
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          rw [Hv, H3 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg), dif_pos hi2, hy2, hcx]; try rfl]
        iapply HΦ
        iframe

      · (try wp_auto)
        wp_for_post
        iframe
        iexists (iw + W64 3)
        iframe
        ipureintro
        refine ⟨by wd, ?_⟩
        rw [show uint.nat (iw + W64 3) = uint.nat iw + 3 by wd, Hv, H3 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg),
          dif_pos hi2, hy2, hcx]
        try rfl

    wp_if_destruct
    · wp_if_destruct
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          exact Hshort (by wd)]
        iapply HΦ
        iframe

      have hi1 : uint.nat iw + 1 < bs.length := by wd
      (try wp_auto)
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by wd, by wd⟩)]
      wp_apply wp_load_slice_index b (sint.Z (iw + W64 1)) bs dq (bs[uint.nat iw + 1]'hi1) (by wd)
        $$ [Hb] as Hb
      · iframe; ipureintro
        have : (sint.Z (iw + W64 1)).toNat = uint.nat iw + 1 := by wd
        rw [this]; simp
      obtain ⟨y1, hy1⟩ : ∃ y, bs[uint.nat iw + 1]'hi1 = y := ⟨_, rfl⟩
      rw [hy1]
      wp_if_destruct
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          exact Hbad hi1 y1 hy1 (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg)]
        iapply HΦ
        iframe

      (try wp_auto)
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by wd, by wd⟩)]
      wp_apply wp_load_slice_index b (sint.Z (iw + W64 1)) bs dq (bs[uint.nat iw + 1]'hi1) (by wd)
        $$ [Hb] as Hb
      · iframe; ipureintro
        have : (sint.Z (iw + W64 1)).toNat = uint.nat iw + 1 := by wd
        rw [this]; simp
      rw [hy1]
      wp_if_destruct
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          exact Hbad hi1 y1 hy1 (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg)]
        iapply HΦ
        iframe

      wp_if_destruct
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          rw [Hv, H4 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg), dif_neg (by wd)]]
        iapply HΦ
        iframe

      have hi3 : uint.nat iw + 3 < bs.length := by wd
      have hi2 : uint.nat iw + 2 < bs.length := by wd
      (try wp_auto)
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by wd, by wd⟩)]
      wp_apply wp_load_slice_index b (sint.Z (iw + W64 2)) bs dq (bs[uint.nat iw + 2]'hi2) (by wd)
        $$ [Hb] as Hb
      · iframe; ipureintro
        have : (sint.Z (iw + W64 2)).toNat = uint.nat iw + 2 := by wd
        rw [this]; simp
      obtain ⟨y2, hy2⟩ : ∃ y, bs[uint.nat iw + 2]'hi2 = y := ⟨_, rfl⟩
      rw [hy2]
      wp_apply wp_cont
      cases hcx : utf8Cont y2
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          rw [Hv, H4 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg), dif_pos hi3, hy2, hcx]; try rfl]
        iapply HΦ
        iframe

      (try wp_auto)
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by wd, by wd⟩)]
      wp_apply wp_load_slice_index b (sint.Z (iw + W64 3)) bs dq (bs[uint.nat iw + 3]'hi3) (by wd)
        $$ [Hb] as Hb
      · iframe; ipureintro
        have : (sint.Z (iw + W64 3)).toNat = uint.nat iw + 3 := by wd
        rw [this]; simp
      obtain ⟨y3, hy3⟩ : ∃ y, bs[uint.nat iw + 3]'hi3 = y := ⟨_, rfl⟩
      rw [hy3]
      wp_apply wp_cont
      cases hcx3 : utf8Cont y3
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          rw [Hv, H4 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg), dif_pos hi3, hy2, hcx, hy3, hcx3]; try rfl]
        iapply HΦ
        iframe

      · (try wp_auto)
        wp_for_post
        iframe
        iexists (iw + W64 4)
        iframe
        ipureintro
        refine ⟨by wd, ?_⟩
        rw [show uint.nat (iw + W64 4) = uint.nat iw + 4 by wd, Hv, H4 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg),
          dif_pos hi3, hy2, hcx, hy3, hcx3]
        try rfl

    wp_if_destruct
    · wp_if_destruct
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          exact Hshort (by wd)]
        iapply HΦ
        iframe

      have hi1 : uint.nat iw + 1 < bs.length := by wd
      (try wp_auto)
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by wd, by wd⟩)]
      wp_apply wp_load_slice_index b (sint.Z (iw + W64 1)) bs dq (bs[uint.nat iw + 1]'hi1) (by wd)
        $$ [Hb] as Hb
      · iframe; ipureintro
        have : (sint.Z (iw + W64 1)).toNat = uint.nat iw + 1 := by wd
        rw [this]; simp
      obtain ⟨y1, hy1⟩ : ∃ y, bs[uint.nat iw + 1]'hi1 = y := ⟨_, rfl⟩
      rw [hy1]
      wp_if_destruct
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          exact Hbad hi1 y1 hy1 (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg)]
        iapply HΦ
        iframe

      (try wp_auto)
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by wd, by wd⟩)]
      wp_apply wp_load_slice_index b (sint.Z (iw + W64 1)) bs dq (bs[uint.nat iw + 1]'hi1) (by wd)
        $$ [Hb] as Hb
      · iframe; ipureintro
        have : (sint.Z (iw + W64 1)).toNat = uint.nat iw + 1 := by wd
        rw [this]; simp
      rw [hy1]
      wp_if_destruct
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          exact Hbad hi1 y1 hy1 (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg)]
        iapply HΦ
        iframe

      wp_if_destruct
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          rw [Hv, H4 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg), dif_neg (by wd)]]
        iapply HΦ
        iframe

      have hi3 : uint.nat iw + 3 < bs.length := by wd
      have hi2 : uint.nat iw + 2 < bs.length := by wd
      (try wp_auto)
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by wd, by wd⟩)]
      wp_apply wp_load_slice_index b (sint.Z (iw + W64 2)) bs dq (bs[uint.nat iw + 2]'hi2) (by wd)
        $$ [Hb] as Hb
      · iframe; ipureintro
        have : (sint.Z (iw + W64 2)).toNat = uint.nat iw + 2 := by wd
        rw [this]; simp
      obtain ⟨y2, hy2⟩ : ∃ y, bs[uint.nat iw + 2]'hi2 = y := ⟨_, rfl⟩
      rw [hy2]
      wp_apply wp_cont
      cases hcx : utf8Cont y2
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          rw [Hv, H4 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg), dif_pos hi3, hy2, hcx]; try rfl]
        iapply HΦ
        iframe

      (try wp_auto)
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by wd, by wd⟩)]
      wp_apply wp_load_slice_index b (sint.Z (iw + W64 3)) bs dq (bs[uint.nat iw + 3]'hi3) (by wd)
        $$ [Hb] as Hb
      · iframe; ipureintro
        have : (sint.Z (iw + W64 3)).toNat = uint.nat iw + 3 := by wd
        rw [this]; simp
      obtain ⟨y3, hy3⟩ : ∃ y, bs[uint.nat iw + 3]'hi3 = y := ⟨_, rfl⟩
      rw [hy3]
      wp_apply wp_cont
      cases hcx3 : utf8Cont y3
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          rw [Hv, H4 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg), dif_pos hi3, hy2, hcx, hy3, hcx3]; try rfl]
        iapply HΦ
        iframe

      · (try wp_auto)
        wp_for_post
        iframe
        iexists (iw + W64 4)
        iframe
        ipureintro
        refine ⟨by wd, ?_⟩
        rw [show uint.nat (iw + W64 4) = uint.nat iw + 4 by wd, Hv, H4 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg),
          dif_pos hi3, hy2, hcx, hy3, hcx3]
        try rfl

    wp_if_destruct
    · (try wp_auto)
      wp_for_post
      rw [← show utf8Valid bs = false by
        exact Hshort (by wd)]
      iapply HΦ
      iframe

    have hi1 : uint.nat iw + 1 < bs.length := by wd
    (try wp_auto)
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by wd, by wd⟩)]
    wp_apply wp_load_slice_index b (sint.Z (iw + W64 1)) bs dq (bs[uint.nat iw + 1]'hi1) (by wd)
      $$ [Hb] as Hb
    · iframe; ipureintro
      have : (sint.Z (iw + W64 1)).toNat = uint.nat iw + 1 := by wd
      rw [this]; simp
    obtain ⟨y1, hy1⟩ : ∃ y, bs[uint.nat iw + 1]'hi1 = y := ⟨_, rfl⟩
    rw [hy1]
    wp_if_destruct
    · (try wp_auto)
      wp_for_post
      rw [← show utf8Valid bs = false by
        exact Hbad hi1 y1 hy1 (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg)]
      iapply HΦ
      iframe

    (try wp_auto)
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by wd, by wd⟩)]
    wp_apply wp_load_slice_index b (sint.Z (iw + W64 1)) bs dq (bs[uint.nat iw + 1]'hi1) (by wd)
      $$ [Hb] as Hb
    · iframe; ipureintro
      have : (sint.Z (iw + W64 1)).toNat = uint.nat iw + 1 := by wd
      rw [this]; simp
    rw [hy1]
    wp_if_destruct
    · (try wp_auto)
      wp_for_post
      rw [← show utf8Valid bs = false by
        exact Hbad hi1 y1 hy1 (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg)]
      iapply HΦ
      iframe

    (try wp_auto)
    wp_if_destruct
    · wp_if_destruct
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          rw [Hv, H3 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg), dif_neg (by wd)]]
        iapply HΦ
        iframe

      have hi2 : uint.nat iw + 2 < bs.length := by wd
      (try wp_auto)
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by wd, by wd⟩)]
      wp_apply wp_load_slice_index b (sint.Z (iw + W64 2)) bs dq (bs[uint.nat iw + 2]'hi2) (by wd)
        $$ [Hb] as Hb
      · iframe; ipureintro
        have : (sint.Z (iw + W64 2)).toNat = uint.nat iw + 2 := by wd
        rw [this]; simp
      obtain ⟨y2, hy2⟩ : ∃ y, bs[uint.nat iw + 2]'hi2 = y := ⟨_, rfl⟩
      rw [hy2]
      wp_apply wp_cont
      cases hcx : utf8Cont y2
      · (try wp_auto)
        wp_for_post
        rw [← show utf8Valid bs = false by
          rw [Hv, H3 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg), dif_pos hi2, hy2, hcx]; try rfl]
        iapply HΦ
        iframe

      · (try wp_auto)
        wp_for_post
        iframe
        iexists (iw + W64 3)
        iframe
        ipureintro
        refine ⟨by wd, ?_⟩
        rw [show uint.nat (iw + W64 3) = uint.nat iw + 3 by wd, Hv, H3 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg),
          dif_pos hi2, hy2, hcx]
        try rfl

    wp_if_destruct
    · (try wp_auto)
      wp_for_post
      rw [← show utf8Valid bs = false by
        rw [Hv, H4 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg), dif_neg (by wd)]]
      iapply HΦ
      iframe

    have hi3 : uint.nat iw + 3 < bs.length := by wd
    have hi2 : uint.nat iw + 2 < bs.length := by wd
    (try wp_auto)
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by wd, by wd⟩)]
    wp_apply wp_load_slice_index b (sint.Z (iw + W64 2)) bs dq (bs[uint.nat iw + 2]'hi2) (by wd)
      $$ [Hb] as Hb
    · iframe; ipureintro
      have : (sint.Z (iw + W64 2)).toNat = uint.nat iw + 2 := by wd
      rw [this]; simp
    obtain ⟨y2, hy2⟩ : ∃ y, bs[uint.nat iw + 2]'hi2 = y := ⟨_, rfl⟩
    rw [hy2]
    wp_apply wp_cont
    cases hcx : utf8Cont y2
    · (try wp_auto)
      wp_for_post
      rw [← show utf8Valid bs = false by
        rw [Hv, H4 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg), dif_pos hi3, hy2, hcx]; try rfl]
      iapply HΦ
      iframe

    (try wp_auto)
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by wd, by wd⟩)]
    wp_apply wp_load_slice_index b (sint.Z (iw + W64 3)) bs dq (bs[uint.nat iw + 3]'hi3) (by wd)
      $$ [Hb] as Hb
    · iframe; ipureintro
      have : (sint.Z (iw + W64 3)).toNat = uint.nat iw + 3 := by wd
      rw [this]; simp
    obtain ⟨y3, hy3⟩ : ∃ y, bs[uint.nat iw + 3]'hi3 = y := ⟨_, rfl⟩
    rw [hy3]
    wp_apply wp_cont
    cases hcx3 : utf8Cont y3
    · (try wp_auto)
      wp_for_post
      rw [← show utf8Valid bs = false by
        rw [Hv, H4 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg), dif_pos hi3, hy2, hcx, hy3, hcx3]; try rfl]
      iapply HΦ
      iframe

    · (try wp_auto)
      wp_for_post
      iframe
      iexists (iw + W64 4)
      iframe
      ipureintro
      refine ⟨by wd, ?_⟩
      rw [show uint.nat (iw + W64 4) = uint.nat iw + 4 by wd, Hv, H4 (by wd), dif_pos hi1, hy1, if_neg (by unfold utf8Lo utf8Hi; (repeat' split) <;> wg),
        dif_pos hi3, hy2, hcx, hy3, hcx3]
      try rfl
  · have hge : bs.length ≤ uint.nat iw := by rw [Hlen.1] at *; word
    rw [← show utf8Valid bs = true by rw [Hv, utf8Valid_drop_end bs _ hge]]
    iapply HΦ
    iframe

end proof

end models_lab.pbcodec
end Perennial

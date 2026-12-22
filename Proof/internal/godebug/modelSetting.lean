/-
The proof of `modelSetting.spec` (`Spec/internal/godebug/modelSetting.lean`).
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.internal.godebug.modelSetting
public import Perennial.Spec.internal.gomodel.Choose
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace internal.godebug

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.godebug.Assumptions]

set_option hygiene false in
/-- The next iteration: the loop's invariant again. -/
local macro "ms_next" : tactic => `(tactic| (
  wp_for_post
  iframe
  iexists _, _, _
  simp only [named]
  iframe
  ipureintro
  refine ⟨?_, ?_, ?_, ?_⟩ <;> word))

set_option hygiene false in
/-- At a separator (`i = -1`, or `env[i]` a comma): the entry `env[i+1:end]`, returned if it sets `name`. -/
local macro "ms_entry" : tactic => `(tactic| (
  wp_if_destruct
  · rename_i hq
    rw [ite_eq_left (by word)]
    wp_auto
    wp_if_destruct
    · rw [ite_eq_left (by word)]
      wp_auto
      generalize Ha : List.take _ (List.drop (sint.nat (q + W64 1)) env) = av
      ihave HJ : (∃ j : w64, "j" ∷ j_ptr ↦ j ∗ "%Hj" ∷ ⌜0 ≤ sint.Z j⌝ : IProp GF) $$ [j]
      · iexists _
        simp only [named]
        iframe
        ipureintro
        word
      wp_for HJ
      wp_apply _root_.Perennial.github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hal
      by_cases hjl : sint.Z j < sint.Z (W64 av.length)
      · simp only [hjl, _root_.decide_true, ↓reduceIte]
        wp_auto
        obtain ⟨y, hy⟩ : ∃ y, av[sint.nat j]? = some y := ⟨_, List.getElem?_eq_getElem (by word)⟩
        rw [ite_eq_left (by word), hy]
        wp_auto
        wp_if_destruct
        · wp_apply wp_Choose as %b Hb
          cases b
          · wp_auto
            rw [ite_eq_left (by word)]
            wp_auto
            wp_for_post
            wp_for_post
            iapply HΦ
            itrivial
          · wp_auto
            wp_for_post
            wp_for_post
            iapply HΦ
            itrivial
        · wp_for_post
          iframe
          iexists _
          simp only [named]
          iframe
          ipureintro
          word
      · simp only [hjl, _root_.decide_false]
        rw [ite_eq_right (by simp only [decide_eq_true_eq]; intro h; exact Bool.false_ne_true (go.intoVal_inj h)),
          ite_eq_left (by simp)]
        wp_auto
        wp_for_post
        iapply HΦ
        itrivial
    · ms_next
  · ms_next))

theorem modelSetting.wp_proof
    (wp_Choose : internal.gomodel.Choose.spec (GF := GF) (hG := hG)) :
    modelSetting.spec (GF := GF) (hG := hG) := by
  intro env name
  wp_start
  wp_auto
  wp_apply _root_.Perennial.github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  ihave HI : (∃ (e q i : w64) , "Hend" ∷ end_ptr ↦ e ∗ "eq" ∷ eq_ptr ↦ q ∗ "i" ∷ i_ptr ↦ i ∗
      "%Hi" ∷ ⌜sint.Z i < sint.Z e ∧ sint.Z e ≤ env.length ∧
        (sint.Z q = -1 ∨ sint.Z i < sint.Z q ∧ sint.Z q < sint.Z e) ∧
        (-1 ≤ sint.Z i ∨ sint.Z i = -2)⌝ : IProp GF) $$ [«end» eq i]
  · iexists _, _, _
    simp only [named]
    iframe
    ipureintro
    refine ⟨by word, by word, Or.inl (by word), Or.inl (by word)⟩
  wp_for HI
  have hm1 : sint.Z (W64 (-1)) = -1 := by decide
  by_cases hlt : sint.Z (W64 (-1)) ≤ sint.Z i
  · simp only [hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    by_cases h1 : i = W64 (-1)
    · subst h1
      simp only [_root_.decide_true]
      wp_auto
      ms_entry
    · have hi0 : 0 ≤ sint.Z i := by word
      obtain ⟨x, hx⟩ : ∃ x, env[sint.nat i]? = some x := ⟨_, List.getElem?_eq_getElem (by word)⟩
      simp only [h1, _root_.decide_false]
      wp_auto
      rw [ite_eq_left hi0, hx]
      wp_auto
      wp_if_destruct
      · ms_entry
      · rw [ite_eq_left hi0, hx]
        wp_auto
        wp_if_destruct <;> ms_next
  · simp only [hlt, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    itrivial

end proof

end internal.godebug
end Perennial

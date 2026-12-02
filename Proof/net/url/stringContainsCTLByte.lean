/-
The proof of `stringContainsCTLByte.spec` (`Spec/net/url/stringContainsCTLByte.lean`).
-/
module

public import Spec.net.url.stringContainsCTLByte

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)

namespace net.url

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : net.url.Assumptions]

private theorem any_take_succ (s : List w8) (p : w8 → Bool) (i : Nat) (x : w8)
    (hx : s[i]? = some x) : (s.take (i + 1)).any p = ((s.take i).any p || p x) := by
  rw [List.take_add_one, hx]; simp [List.any_append]

theorem stringContainsCTLByte.wp_proof : stringContainsCTLByte.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start
  wp_auto
  ihave HI : (∃ (i : w64), "i" ∷ i_ptr ↦ i ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.nat i ≤ s.length ∧ (s.take (sint.nat i)).any ctlByte = false⌝ :
      IProp GF) $$ [i]
  · iexists W64 0
    iframe
    ipureintro
    refine ⟨by word, by word, ?_⟩
    rw [show sint.nat (W64 0) = 0 from rfl]; simp
  wp_for HI
  wp_apply wp_string_len as %Hl
  by_cases hlt : sint.Z i < sint.Z (W64 (s.length : Int))
  · simp only [hlt, _root_.decide_true, ↓reduceIte]
    have hi : sint.nat i < s.length := by word
    obtain ⟨x, hx⟩ : ∃ x, s[sint.nat i]? = some x := ⟨_, List.getElem?_eq_getElem hi⟩
    wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true Hi.1), hx]
    wp_auto
    have hlt32 : (x < W8 32) ↔ uint.Z x < uint.Z (W8 32) := by
      constructor <;> intro h <;> word
    by_cases h1 : uint.Z x < uint.Z (W8 32)
    · have hres : containsCTL s = true := by
        unfold containsCTL
        rw [List.any_eq_true]
        exact ⟨x, List.mem_of_getElem? hx, by unfold ctlByte; exact decide_eq_true (Or.inl (hlt32.2 h1))⟩
      simp only [h1, _root_.decide_true, ↓reduceIte]
      wp_auto
      wp_for_post
      rw [hres]
      iapply HΦ; ipureintro; exact Hl
    · simp only [h1, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      by_cases h2 : x = W8 127
      · have hres : containsCTL s = true := by
          unfold containsCTL
          rw [List.any_eq_true]
          exact ⟨x, List.mem_of_getElem? hx, by unfold ctlByte; exact decide_eq_true (Or.inr h2)⟩
        simp only [h2, _root_.decide_true, ↓reduceIte]
        wp_auto
        wp_for_post
        rw [hres]
        iapply HΦ; ipureintro; exact Hl
      · simp only [h2, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
        wp_auto
        wp_for_post
        iframe
        iexists _
        iframe
        ipureintro
        have hn : sint.nat (i + W64 1) = sint.nat i + 1 := by word
        refine ⟨by word, by omega, ?_⟩
        rw [hn, any_take_succ s _ _ x hx, Hi.2.2]
        have : ctlByte x = false := by
          unfold ctlByte; simp only [decide_eq_false_iff_not, not_or]
          exact ⟨fun h => h1 (hlt32.1 h), h2⟩
        simp [this]
  · simp only [hlt, decide_false, false_neq_true, _root_.decide_true, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    have hi : sint.nat i = s.length := by word
    have := Hi.2.2
    rw [hi, List.take_length] at this
    unfold containsCTL
    rw [this]
    iapply HΦ; ipureintro; exact Hl

end proof

end net.url
end Perennial

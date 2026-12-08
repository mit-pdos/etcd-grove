/-
`sort.insertionSort` with a clock-reading `Less` (`sort.insertionSort.gapSpec`,
`Proof/sort/GapSpecs.lean`): the loops of `insertionSortAnyLess.lean`, with the clock as the slack
cursor. Outer invariant: `[a, i)` near-sorted within `t − t0`; inner: `sortGap.insInv` (the swaps
answer `true`, costing nothing; the stopping `false` answer adds its gap).
-/
module

public import Proof.sort.GapSpecs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std
open sortGap

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.sort.Assumptions]

theorem sort.insertionSort.wp_proofGap :
    EtcdGrove.sort.insertionSort.gapSpec (GF := GF) (hG := hG) :=
    fun E x R clk key l a b t0 => by
  wp_start as ⟨#Hs, Hl, Hc, %Hb⟩
  wp_auto
  ihave HI1 : (∃ (i : w64) (L : List E) (t : Int),
      "i" ∷ i_ptr ↦ i ∗
      "Hl" ∷ R L ∗
      "Hc" ∷ clk t ∗
      "%Hi" ∷ ⌜sint.Z a + 1 ≤ sint.Z i ∧ sint.Z i ≤ max (sint.Z a + 1) (sint.Z b) ∧
        SwapsOn (sint.nat a) (sint.nat b) l L ∧ t0 ≤ t ∧
        nearOn key (t - t0) (sint.nat a) (sint.nat i) L⌝ : IProp GF) $$ [i Hl Hc]
  · iexists (a + W64 1), l, t0
    iframe
    ipureintro
    exact ⟨by word, by word, .refl _, Int.le_refl _, nearOn_short (by word)⟩
  wp_for HI1
  obtain ⟨Hi1, Hi2, HP, Ht, Hnear⟩ := Hi
  by_cases Hif : sint.Z i < sint.Z b
  · simp only [Hif, _root_.decide_true, ↓reduceIte]
    wp_auto
    ihave HI2 : (∃ (j : w64) (L' : List E) (t' : Int),
        "j" ∷ j_ptr ↦ j ∗
        "Hl" ∷ R L' ∗
        "Hc" ∷ clk t' ∗
        "%Hj" ∷ ⌜sint.Z a ≤ sint.Z j ∧ sint.Z j ≤ sint.Z i ∧
          SwapsOn (sint.nat a) (sint.nat b) l L' ∧ t0 ≤ t' ∧
          insInv key (t' - t0) (sint.nat a) (sint.nat i) (sint.nat j) L'⌝ : IProp GF)
        $$ [j Hl Hc]
    · iexists i, L, t
      iframe
      ipureintro
      exact ⟨by word, by word, HP, Ht, insInv_init Hnear⟩
    wp_for HI2
    obtain ⟨Hj1, Hj2, HP', Ht', Hins⟩ := Hj
    have HL' := HP'.length
    wp_if_destruct
    · list_elem L' (sint.nat j) as x0
      list_elem L' (sint.nat (j - W64 1)) as x1
      wp_apply wp_gap_Less x R clk key L' j (j - W64 1) x0 x1 t' (by word) (by word)
        Hx0_lookup Hx1_lookup $$ [$Hs $Hl $Hc] as %r ⟨Hl, %v, Hc, %Hv⟩
      obtain ⟨Hv1, Hvt, Hvf⟩ := Hv
      have hk : sint.nat j = sint.nat (j - W64 1) + 1 := by word
      cases r
      · bool_if
        wp_for_post
        iframe
        iexists (i + W64 1), L', v
        iframe
        ipureintro
        refine ⟨by word, by word, HP', by omega, ?_⟩
        have hi1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
        rw [hi1]
        have := insInv_stop (g := v - t') (by omega) (by have := Hvf rfl; omega) (by word)
          (by word) (Or.inr ⟨x1, x0, by rw [hk]; simpa using Hx1_lookup, Hx0_lookup,
            Hvf rfl⟩) Hins
        exact nearOn_mono this (Nat.le_refl _) (Nat.le_refl _) (by omega)
      · bool_if
        wp_auto
        wp_apply wp_gap_Swap x R clk key L' j (j - W64 1) x0 x1 (by word) (by word)
          Hx0_lookup Hx1_lookup $$ [$Hs $Hl] as Hl
        wp_for_post
        iframe
        iexists (j - W64 1), _, v
        iframe
        ipureintro
        have Hsw : IsSwapAdj L' ((L'.set (sint.nat j) x1).set (sint.nat (j - W64 1)) x0)
            (sint.nat (j - W64 1)) x1 x0 := by
          have := isSwapAdj_set' (k := sint.nat (j - W64 1)) Hx1_lookup (by rw [← hk]; exact Hx0_lookup)
          rw [← hk] at this
          exact this
        refine ⟨by word, by word,
          HP'.step _ _ x0 x1 (by word) (by word) (by word) (by word) Hx0_lookup Hx1_lookup,
          by omega, ?_⟩
        exact insInv_swap (by omega) Hsw (Hvt rfl) (by word) (by word)
          (insInv_mono (D := t' - t0) (by omega) (by rw [← hk]; exact Hins))
    · wp_for_post
      iframe
      iexists (i + W64 1), L', t'
      iframe
      ipureintro
      refine ⟨by word, by word, HP', Ht', ?_⟩
      have hi1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
      rw [hi1]
      have := insInv_stop (g := 0) (by omega) (Int.le_refl _) (by word) (by word)
        (Or.inl (by word)) Hins
      exact nearOn_mono this (Nat.le_refl _) (Nat.le_refl _) (by omega)
  · simp only [Hif, decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    exact ⟨Ht, HP, nearOn_mono Hnear (Nat.le_refl _) (by word) (Int.le_refl _)⟩

end proof

end EtcdGrove
end Perennial

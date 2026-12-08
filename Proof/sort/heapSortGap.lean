/-
`sort.heapSort` with a clock-reading `Less` (`sort.heapSort.gapSpec`, `Proof/sort/GapSpecs.lean`):
`heapSortAnyLess.lean`'s loops. Heapify: the subtrees from `i+1` on are heaps within `t − t0`
(`sortGap.heapOn`); read-out: `sortGap.extState` (`Proof/sort/HeapNear.lean`).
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

theorem sort.heapSort.wp_proofGap
    (wp_siftDown : EtcdGrove.sort.siftDown.gapSpec (GF := GF) (hG := hG)) :
    EtcdGrove.sort.heapSort.gapSpec (GF := GF) (hG := hG) := fun E x R clk key l a b t0 => by
  wp_start as ⟨#Hs, Hl, Hc, %Hab⟩
  wp_auto
  have hn : sint.Z (b - a) = sint.Z b - sint.Z a := by word
  have hn' : sint.nat (b - a) = sint.nat b - sint.nat a := by word
  have hi0 : sint.Z (BitVec.sdiv (b - a - W64 1) (W64 2)) = (sint.Z b - sint.Z a - 1) / 2 := by
    rw [slices.sdiv2_nonneg _ (by word)]; word
  -- the heapify loop
  ihave HI1 : (∃ (i_val : w64) (L : List E) (t : Int),
      "i" ∷ i_ptr ↦ i_val ∗
      "Hl" ∷ R L ∗
      "Hc" ∷ clk t ∗
      "%Hir" ∷ ⌜-1 ≤ sint.Z i_val ∧ sint.Z i_val ≤ sint.Z b - sint.Z a - 1 ∧
        SwapsOn (sint.nat a) (sint.nat b) l L ∧ t0 ≤ t ∧
        heapOn key (t - t0) (sint.nat a) (sint.nat (i_val + W64 1)) (sint.nat (b - a))
          (fun _ => False) L⌝ : IProp GF)
      $$ [i Hl Hc]
  · iexists _, l, t0
    iframe
    ipureintro
    refine ⟨by omega, by omega, .refl _, Int.le_refl _, heapOn_leaves ?_⟩
    have h2 : sint.Z (BitVec.sdiv (b - a - W64 1) (W64 2) + W64 1) =
        (sint.Z b - sint.Z a - 1) / 2 + 1 := by word
    word
  wp_for HI1
  obtain ⟨Hi1, Hi2, HP1, Ht1, Hh1⟩ := Hir
  have hl1 := HP1.length
  wp_if_destruct
  · have hlo : sint.nat (i_val + W64 1) = sint.nat i_val + 1 := by
      have h0 : 0 ≤ sint.Z i_val := by
        rcases Int.lt_or_le (sint.Z i_val) 0 with hc | hc
        · have hc' : ¬ (sint.Z (W64 0) ≤ sint.Z i_val) := by word
          simp at Hif; omega
        · exact hc
      word
    rw [hlo] at Hh1
    wp_apply wp_siftDown E x R clk key L i_val (b - a) a t t0 $$ [Hl Hc]
      with %L' %t' ⟨Hl, Hc, %HP'⟩
    · iframe Hl; iframe Hc; iframe #; ipureintro
      exact ⟨by word, by word, by word, by word, by word, by word, Ht1, heapOn_lower Hh1⟩
    obtain ⟨Ht', HP', Hh'⟩ := HP'
    wp_for_post
    iframe
    iexists (i_val - W64 1), L', t'
    iframe
    ipureintro
    refine ⟨by word, by word, HP1.trans (HP'.mono (by word) (by word)), by omega, ?_⟩
    have hlo' : sint.nat (i_val - W64 1 + W64 1) = sint.nat i_val := by word
    rw [hlo']
    exact Hh'
  · -- the sorting loop
    have h0 : sint.Z i_val < 0 := by
      rcases Int.lt_or_le (sint.Z i_val) 0 with hc | hc
      · exact hc
      · have hc' : sint.Z (W64 0) ≤ sint.Z i_val := by word
        simp at Hif; omega
    have hlo : sint.nat (i_val + W64 1) = 0 := by word
    rw [hlo] at Hh1
    ihave HI2 : (∃ (i_val : w64) (L : List E) (t : Int),
        "i" ∷ i_ptr ↦ i_val ∗
        "Hl" ∷ R L ∗
        "Hc" ∷ clk t ∗
        "%Hir" ∷ ⌜-1 ≤ sint.Z i_val ∧ sint.Z i_val ≤ sint.Z b - sint.Z a - 1 ∧
          SwapsOn (sint.nat a) (sint.nat b) l L ∧ t0 ≤ t ∧
          extState key (t - t0) (sint.nat a) (sint.nat (i_val + W64 1)) (sint.nat (b - a)) L⌝ :
          IProp GF) $$ [i Hl Hc]
    · iexists _, L, t
      iframe
      ipureintro
      refine ⟨by word, by word, HP1, Ht1, ?_⟩
      have hk : ∀ n, n = sint.nat (b - a) →
          extState key (t - t0) (sint.nat a) n (sint.nat (b - a)) L :=
        fun n hn => by subst hn; exact extState_init Hh1
      exact hk _ (by word)
    wp_for HI2
    obtain ⟨Hj1, Hj2, HP2, Ht2, Hext⟩ := Hir
    have hl2 := HP2.length
    wp_if_destruct
    · list_elem L (sint.nat a) as x0
      list_elem L (sint.nat (a + i_val)) as xi
      wp_apply wp_gap_Swap x R clk key L a (a + i_val) x0 xi (by word) (by word) Hx0_lookup
        Hxi_lookup $$ [$Hs $Hl] as Hl
      have hni : sint.nat (i_val + W64 1) = sint.nat i_val + 1 := by word
      have hai : sint.nat (a + i_val) = sint.nat a + sint.nat i_val := by word
      rw [hni] at Hext
      have Hxi' := Hxi_lookup
      rw [hai] at Hxi'
      have Hpre := extState_swap_pre Hext (by simpa using Hx0_lookup) Hxi'
      wp_apply wp_siftDown E x R clk key ((L.set (sint.nat a) xi).set (sint.nat (a + i_val)) x0)
        (W64 0) i_val a t t0 $$ [Hl Hc]
        with %L3 %t3 ⟨Hl, Hc, %HP4⟩
      · iframe Hl; iframe Hc; iframe #; ipureintro
        refine ⟨by word, by word, by word, by word, by simp; word, by simp; word, Ht2, ?_⟩
        have h0 : sint.nat (W64 0) = 0 := by word
        rw [h0, hai]
        exact Hpre
      obtain ⟨Ht4, HP4, Hh4⟩ := HP4
      have h0 : sint.nat (W64 0) = 0 := by word
      rw [h0] at HP4 Hh4
      rw [hai] at HP4
      simp only [Nat.add_zero] at HP4
      wp_for_post
      iframe
      iexists (i_val - W64 1), L3, t3
      iframe
      ipureintro
      refine ⟨by word, by word, ?_, by omega, ?_⟩
      · refine (HP2.step _ _ _ _ (by word) (by word) (by word) (by word) Hx0_lookup
          Hxi_lookup).trans ?_
        rw [hai]
        exact HP4.mono (by omega) (by word)
      · have hlo' : sint.nat (i_val - W64 1 + W64 1) = sint.nat i_val := by word
        rw [hlo']
        exact extState_step Hext (by simpa using Hx0_lookup) Hxi' (by word) HP4 Hh4
          (by omega) (by omega)
    · iapply HΦ
      iframe
      ipureintro
      have hlo' : sint.nat (i_val + W64 1) = 0 := by word
      rw [hlo'] at Hext
      have := extState_done Hext
      refine ⟨Ht2, HP2, ?_⟩
      have hb : sint.nat a + sint.nat (b - a) = sint.nat b := by word
      rw [hb] at this
      exact this

end proof

end EtcdGrove
end Perennial

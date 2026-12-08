/-
`sort.partialInsertionSort` with a clock-reading `Less` (`sort.partialInsertionSort.gapSpec`,
`Proof/sort/GapSpecs.lean`, global): the loops of `partialInsertionSortAnyLess.lean`, with the
global state `sortGap.pisG` (every swap is of a strictly inverted adjacent pair: `pisG_swap`), the
scan's prefix `[a, i)` near-sorted, and the left shift's `insInv` until it stops or crosses below
`a` (`pis_cross`; `notes/sort-gap-proof.md`).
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

theorem sort.partialInsertionSort.wp_proofGap :
    EtcdGrove.sort.partialInsertionSort.gapSpec (GF := GF) (hG := hG) :=
    fun E x R clk key l a b U t0 T0 => by
  wp_start as ⟨#Hs, Hl, Hc, %Hab_bound⟩
  obtain ⟨Hb1, Hb2, Hb3, Hb4, HT, HU, HG0⟩ := Hab_bound
  wp_auto
  ihave HI : (∃ (jc i_val : w64) (L : List E) (t : Int),
      "jc" ∷ j_ptr ↦ jc ∗
      "i" ∷ i_ptr ↦ i_val ∗
      "Hl" ∷ R L ∗
      "Hc" ∷ clk t ∗
      "%irange" ∷ ⌜sint.Z a + 1 ≤ sint.Z i_val ∧ sint.Z i_val ≤ sint.Z b ∧
        pisG key U (sint.nat a) (sint.nat b) l T0 t0 t L ∧
        nearOn key (t - T0) (sint.nat a) (sint.nat i_val) L⌝ : IProp GF)
      $$ [j i Hl Hc]
  · iexists _, _, l, t0
    iframe
    ipureintro
    exact ⟨by word, by word, ⟨Int.le_refl _, .refl _, HG0⟩, nearOn_short (by word)⟩
  wp_for HI
  by_cases Hjc : sint.Z jc < sint.Z (W64 5)
  case neg =>
    simp only [Hjc, decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    exact ⟨irange.2.2.1.1, irange.2.2.1.2.1, irange.2.2.1.2.2, fun h => by simp at h⟩
  simp only [Hjc, _root_.decide_true, ↓reduceIte]
  wp_auto
  ihave HS : (∃ (i_val : w64) (L : List E) (t : Int),
      "i" ∷ i_ptr ↦ i_val ∗
      "Hl" ∷ R L ∗
      "Hc" ∷ clk t ∗
      "%irange" ∷ ⌜sint.Z a + 1 ≤ sint.Z i_val ∧ sint.Z i_val ≤ sint.Z b ∧
        pisG key U (sint.nat a) (sint.nat b) l T0 t0 t L ∧
        nearOn key (t - T0) (sint.nat a) (sint.nat i_val) L⌝ : IProp GF)
      $$ [i Hl Hc]
  · iexists _, _, _
    iframe
    ipureintro
    exact irange
  clear irange i_val L t
  wp_for HS
  obtain ⟨Hi1, Hi2, HG1, Hnear1⟩ := irange
  have hlen' : L.length = l.length := HG1.2.1.length
  have HD1 : 0 ≤ t - T0 := by have := HG1.1; omega
  wp_if_destruct
  · list_elem L (sint.nat i_val) as x0
    list_elem L (sint.nat (i_val - W64 1)) as x1
    wp_apply wp_gap_Less x R clk key L i_val (i_val - W64 1) x0 x1 t (by word) (by word)
      Hx0_lookup Hx1_lookup $$ [$Hs $Hl $Hc] as %r ⟨Hl, %tv, Hc, %Htv⟩
    obtain ⟨Htv1, Htvt, Htvf⟩ := Htv
    have hk : sint.nat i_val = sint.nat (i_val - W64 1) + 1 := by word
    cases r
    case false =>
      -- keep scanning
      simp only [Bool.not_false]
      (try bool_if)
      wp_auto
      wp_for_post
      iframe
      iexists (i_val + W64 1), L, tv
      iframe
      ipureintro
      refine ⟨by word, by word, pisG_mono HG1 Htv1, ?_⟩
      have hi1 : sint.nat (i_val + W64 1) = sint.nat i_val + 1 := by word
      rw [hi1]
      have Hx1' : L[sint.nat i_val - 1]? = some x1 := by
        rw [show sint.nat i_val - 1 = sint.nat (i_val - W64 1) by word]; exact Hx1_lookup
      have := insInv_stop (g := tv - t) HD1 (by have := Htvf rfl; omega) (by word)
        (Nat.le_refl _) (Or.inr ⟨x1, x0, Hx1', Hx0_lookup, Htvf rfl⟩) (insInv_init Hnear1)
      exact nearOn_mono this (Nat.le_refl _) (Nat.le_refl _) (by omega)
    simp only [Bool.not_true]
    (try bool_if)
    wp_auto
    wp_if_destruct
    · subst Hif; omega
    wp_if_destruct
    · -- short slice: give up
      wp_for_post
      iapply HΦ
      iframe
      ipureintro
      have HG' := pisG_mono HG1 Htv1
      exact ⟨HG'.1, HG'.2.1, HG'.2.2, fun h => by simp at h⟩
    -- swap `data[i]` and `data[i-1]`
    wp_apply wp_gap_Swap x R clk key L i_val (i_val - W64 1) x0 x1 (by word) (by word)
      Hx0_lookup Hx1_lookup $$ [$Hs $Hl] as Hl
    have Hx0' : L[sint.nat (i_val - W64 1) + 1]? = some x0 := by rw [← hk]; exact Hx0_lookup
    have HG2 : pisG key U (sint.nat a) (sint.nat b) l T0 t0 tv
        ((L.set (sint.nat i_val) x1).set (sint.nat (i_val - W64 1)) x0) := by
      rw [hk]
      exact pisG_swap (pisG_mono HG1 Htv1) HU HT (by word) Hx1_lookup Hx0' (Htvt rfl)
    have Hsw2 : IsSwapAdj L ((L.set (sint.nat i_val) x1).set (sint.nat (i_val - W64 1)) x0)
        (sint.nat (i_val - W64 1)) x1 x0 := by
      rw [hk]; exact isSwapAdj_set' Hx1_lookup Hx0'
    have Hins2 : insInv key (tv - T0) (sint.nat a) (sint.nat i_val) (sint.nat (i_val - W64 1))
        ((L.set (sint.nat i_val) x1).set (sint.nat (i_val - W64 1)) x0) := by
      have Hn : nearOn key (tv - T0) (sint.nat a) (sint.nat i_val) L :=
        nearOn_mono Hnear1 (Nat.le_refl _) (Nat.le_refl _) (by omega)
      rw [hk] at Hn Hsw2 ⊢
      exact pis_swap_init (by omega) Hn Hsw2 (Htvt rfl)
    clear Hsw2
    generalize HL2 : (L.set (sint.nat i_val) x1).set (sint.nat (i_val - W64 1)) x0 = L2 at HG2 Hins2
    have hlen2 : L2.length = l.length := HG2.2.1.length
    -- join point after shifting the smaller element to the left
    wp_bind (If _ _ _)
    iapply wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ L3 t3,
        "Hl" ∷ R L3 ∗ "Hc" ∷ clk t3 ∗ "i" ∷ i_ptr ↦ i_val ∗ "a" ∷ a_ptr ↦ a ∗
        "data" ∷ data_ptr ↦ (interface.ok x : GoInterface) ∗
        "%Hst3" ∷ ⌜pisG key U (sint.nat a) (sint.nat b) l T0 t0 t3 L3 ∧
          nearOn key (t3 - T0) (sint.nat a) (sint.nat i_val + 1) L3⌝)) $$ [Hl Hc i a data]
    · wp_if_destruct
      · ihave HL : (∃ (jl : w64) (L3 : List E) (t3 : Int),
            "jl" ∷ j_ptr ↦ jl ∗
            "Hl" ∷ R L3 ∗
            "Hc" ∷ clk t3 ∗
            "%jrange" ∷ ⌜0 ≤ sint.Z jl ∧ sint.Z jl ≤ sint.Z i_val - 1 ∧
              pisG key U (sint.nat a) (sint.nat b) l T0 t0 t3 L3 ∧
              ((sint.nat a ≤ sint.nat jl ∧
                insInv key (t3 - T0) (sint.nat a) (sint.nat i_val) (sint.nat jl) L3) ∨
               (sint.nat jl < sint.nat a ∧
                nearOn key (t3 - T0) (sint.nat a) (sint.nat i_val + 1) L3))⌝ : IProp GF)
            $$ [j Hl Hc]
        · iexists _, L2, tv
          iframe
          ipureintro
          exact ⟨by word, by word, HG2, Or.inl ⟨by word, Hins2⟩⟩
        wp_for HL
        obtain ⟨Hj1, Hj2, HG3, Hph⟩ := jrange
        have hlen3 : L3.length = l.length := HG3.2.1.length
        have HD3 : 0 ≤ t3 - T0 := by have := HG3.1; omega
        by_cases Hjl : sint.Z (W64 1) ≤ sint.Z jl
        case neg =>
          simp only [Hjl, decide_false, Bool.false_eq_true, ↓reduceIte]
          isplitl []
          · itrivial
          iexists L3, t3
          iframe
          ipureintro
          refine ⟨HG3, ?_⟩
          rcases Hph with ⟨h1, h2⟩ | ⟨_, h2⟩
          · have := insInv_stop (g := 0) HD3 (Int.le_refl _) h1 (by word) (Or.inl (by word)) h2
            exact nearOn_mono this (Nat.le_refl _) (Nat.le_refl _) (by omega)
          · exact h2
        simp only [Hjl, _root_.decide_true, ↓reduceIte]
        wp_auto
        list_elem L3 (sint.nat jl) as y0
        list_elem L3 (sint.nat (jl - W64 1)) as y1
        wp_apply wp_gap_Less x R clk key L3 jl (jl - W64 1) y0 y1 t3 (by word) (by word)
          Hy0_lookup Hy1_lookup $$ [$Hs $Hl $Hc] as %r' ⟨Hl, %tv', Hc, %Htv'⟩
        obtain ⟨Htv1', Htvt', Htvf'⟩ := Htv'
        have hkj : sint.nat jl = sint.nat (jl - W64 1) + 1 := by word
        cases r'
        case false =>
          -- break
          simp only [Bool.not_false]
          (try bool_if)
          wp_auto
          wp_for_post
          isplitl []
          · itrivial
          iexists L3, tv'
          iframe
          ipureintro
          refine ⟨pisG_mono HG3 Htv1', ?_⟩
          rcases Hph with ⟨h1, h2⟩ | ⟨_, h2⟩
          · have Hy1' : L3[sint.nat jl - 1]? = some y1 := by
              rw [show sint.nat jl - 1 = sint.nat (jl - W64 1) by word]; exact Hy1_lookup
            have := insInv_stop (g := tv' - t3) HD3 (by have := Htvf' rfl; omega) h1 (by word)
              (Or.inr ⟨y1, y0, Hy1', Hy0_lookup, Htvf' rfl⟩) h2
            exact nearOn_mono this (Nat.le_refl _) (Nat.le_refl _) (by omega)
          · exact nearOn_mono h2 (Nat.le_refl _) (Nat.le_refl _) (by omega)
        simp only [Bool.not_true]
        (try bool_if)
        wp_auto
        wp_apply wp_gap_Swap x R clk key L3 jl (jl - W64 1) y0 y1 (by word) (by word)
          Hy0_lookup Hy1_lookup $$ [$Hs $Hl] as Hl
        have Hy0' : L3[sint.nat (jl - W64 1) + 1]? = some y0 := by rw [← hkj]; exact Hy0_lookup
        have Hsw4 : IsSwapAdj L3 ((L3.set (sint.nat jl) y1).set (sint.nat (jl - W64 1)) y0)
            (sint.nat (jl - W64 1)) y1 y0 := by
          rw [hkj]; exact isSwapAdj_set' Hy1_lookup Hy0'
        wp_for_post
        iframe
        iexists (jl - W64 1), _, tv'
        iframe
        ipureintro
        refine ⟨by word, by word, ?_, ?_⟩
        · rw [hkj]
          exact pisG_swap (pisG_mono HG3 Htv1') HU HT (by word) Hy1_lookup Hy0' (Htvt' rfl)
        · rcases Hph with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_cases hja : sint.nat a < sint.nat jl
            · left
              exact ⟨by word, insInv_swap (by omega) Hsw4 (Htvt' rfl) (by word) (by word)
                (insInv_mono (D := t3 - T0) (by omega) (by rw [← hkj]; exact h2))⟩
            · right
              refine ⟨by word, ?_⟩
              have ha : sint.nat a = sint.nat (jl - W64 1) + 1 := by omega
              have hU' := HU
              have HGm := (pisG_mono HG3 Htv1').2.2
              have h2' := insInv_mono (D := t3 - T0) (D' := tv' - T0) (by omega) h2
              rw [ha] at hU' HGm h2' ⊢
              rw [← hkj] at h2'
              exact pis_cross hU' (by word) HGm (by rw [hkj] at h2'; exact h2') Hsw4
          · right
            exact ⟨by word, nearOn_swap_outside (nearOn_mono h2 (Nat.le_refl _)
              (Nat.le_refl _) (by omega)) Hsw4 (Or.inl (by word))⟩
      · isplitl []
        · itrivial
        iexists L2, tv
        iframe
        ipureintro
        refine ⟨HG2, ?_⟩
        have hia : sint.nat (i_val - W64 1) = sint.nat a := by word
        rw [hia] at Hins2
        have := insInv_stop (g := 0) (by have := HG2.1; omega) (Int.le_refl _) (Nat.le_refl _)
          (by word) (Or.inl rfl) Hins2
        exact nearOn_mono this (Nat.le_refl _) (Nat.le_refl _) (by omega)
    iintro %v ⟨%Hv, HQ⟩
    subst Hv
    icases HQ with ⟨%L3, %t3, HQ⟩
    iNamed HQ
    obtain ⟨HG3, Hnear3⟩ := Hst3
    wp_auto
    wp_if_destruct
    · ihave HRt : (∃ (jr : w64) (L4 : List E) (t4 : Int),
          "jr" ∷ j_ptr ↦ jr ∗
          "Hl" ∷ R L4 ∗
          "Hc" ∷ clk t4 ∗
          "%jrange" ∷ ⌜sint.Z i_val < sint.Z jr ∧ sint.Z jr ≤ sint.Z b ∧
            pisG key U (sint.nat a) (sint.nat b) l T0 t0 t4 L4 ∧
            nearOn key (t4 - T0) (sint.nat a) (sint.nat i_val) L4⌝ : IProp GF)
          $$ [j Hl Hc]
      · iexists _, L3, t3
        iframe
        ipureintro
        exact ⟨by word, by word, HG3, nearOn_mono Hnear3 (Nat.le_refl _) (by omega)
          (Int.le_refl _)⟩
      clear HG3 Hnear3
      wp_for HRt
      obtain ⟨Hj1, Hj2, HG4, Hnear4⟩ := jrange
      have hlen4 : L4.length = l.length := HG4.2.1.length
      wp_if_destruct
      · list_elem L4 (sint.nat jr) as y0
        list_elem L4 (sint.nat (jr - W64 1)) as y1
        wp_apply wp_gap_Less x R clk key L4 jr (jr - W64 1) y0 y1 t4 (by word) (by word)
          Hy0_lookup Hy1_lookup $$ [$Hs $Hl $Hc] as %r' ⟨Hl, %tv', Hc, %Htv'⟩
        obtain ⟨Htv1', Htvt', Htvf'⟩ := Htv'
        have hkj : sint.nat jr = sint.nat (jr - W64 1) + 1 := by word
        cases r'
        case false =>
          -- break
          simp only [Bool.not_false]
          (try bool_if)
          wp_auto
          wp_for_post
          wp_for_post
          iframe
          iexists (jc + W64 1), i_val, L4, tv'
          iframe
          ipureintro
          exact ⟨by word, by word, pisG_mono HG4 Htv1',
            nearOn_mono Hnear4 (Nat.le_refl _) (Nat.le_refl _) (by omega)⟩
        simp only [Bool.not_true]
        (try bool_if)
        wp_auto
        wp_apply wp_gap_Swap x R clk key L4 jr (jr - W64 1) y0 y1 (by word) (by word)
          Hy0_lookup Hy1_lookup $$ [$Hs $Hl] as Hl
        have Hy0' : L4[sint.nat (jr - W64 1) + 1]? = some y0 := by rw [← hkj]; exact Hy0_lookup
        wp_for_post
        iframe
        iexists (jr + W64 1), _, tv'
        iframe
        ipureintro
        refine ⟨by word, by word, ?_, ?_⟩
        · rw [hkj]
          exact pisG_swap (pisG_mono HG4 Htv1') HU HT (by word) Hy1_lookup Hy0' (Htvt' rfl)
        · rw [hkj]
          exact nearOn_swap_outside (nearOn_mono Hnear4 (Nat.le_refl _) (Nat.le_refl _)
            (by omega)) (isSwapAdj_set' Hy1_lookup Hy0') (Or.inr (by word))
      · wp_for_post
        iframe
        iexists (jc + W64 1), i_val, L4, t4
        iframe
        ipureintro
        exact ⟨by word, by word, HG4, Hnear4⟩
    · wp_for_post
      iframe
      iexists (jc + W64 1), i_val, L3, t3
      iframe
      ipureintro
      exact ⟨by word, by word, HG3, nearOn_mono Hnear3 (Nat.le_refl _) (by omega)
        (Int.le_refl _)⟩
  · -- `i = b`: return true
    have hib : i_val = b := by word
    subst hib
    rw [decide_eq_true rfl]
    wp_auto
    wp_for_post
    iapply HΦ
    iframe
    ipureintro
    exact ⟨HG1.1, HG1.2.1, HG1.2.2, fun _ => Hnear1⟩

end proof

end EtcdGrove
end Perennial

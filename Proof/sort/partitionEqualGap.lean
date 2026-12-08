/-
`sort.partitionEqual` with a clock-reading `Less` (`sort.partitionEqual.gapSpec`,
`Proof/sort/GapSpecs.lean`): the loop of `partitionEqualAnyLess.lean`, with `sortGap.gpeq` as the
order: the pivot at `a`, `[a+1, i)` at most the slack above it (`false` answers of `Less(a, i)`),
`(j, b)` strictly above it (`true` answers of `Less(a, j)`). As `partitionGap.lean`.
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

namespace sortGap

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable {E : Type}

/-- `partitionEqual`'s loop invariant (`br1`/`br2`: the first/second inner loop has stopped). -/
def gapPeqInv (R : List E → IProp GF) (clk : Int → IProp GF) (key : E → Int) (l : List E)
    (xp : E) (a b : w64) (t0 : Int) (i_ptr j_ptr : Loc) (br1 br2 : Bool) : IProp GF :=
  iprop(∃ (L : List E) (i_val j_val : w64) (t : Int),
    "Hl" ∷ R L ∗
    "Hc" ∷ clk t ∗
    "i" ∷ i_ptr ↦ i_val ∗
    "j" ∷ j_ptr ↦ j_val ∗
    "%ij_bound" ∷ ⌜(sint.Z a + 1 ≤ sint.Z i_val ∧ sint.Z i_val ≤ sint.Z b) ∧
                   (sint.Z a ≤ sint.Z j_val ∧ sint.Z j_val ≤ sint.Z b - 1)⌝ ∗
    "%HPerm1" ∷ ⌜SwapsOn (sint.nat a) (sint.nat b) l L⌝ ∗
    "%Ht" ∷ ⌜t0 ≤ t⌝ ∗
    "%Hpart" ∷ ⌜gpeq key xp (t - t0) (sint.nat a) (sint.nat b) (sint.nat i_val)
                 (sint.nat j_val) L⌝ ∗
    "%HBr1" ∷ ⌜br1 = true → sint.Z i_val > sint.Z j_val ∨
                 ∀ xi, L[sint.nat i_val]? = some xi → key xp < key xi⌝ ∗
    "%HBr2" ∷ ⌜br2 = true → sint.Z i_val > sint.Z j_val ∨
                 ∀ xj, L[sint.nat j_val]? = some xj → key xj ≤ key xp + (t - t0)⌝)

end defs

end sortGap

set_option hygiene false in
/-- `for i <= j && !data.Less(a, i) { i++ }`. -/
macro "peq_loop1" : tactic => `(tactic| (
  wp_bind (App (App (App (Val doFor) _) _) _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
    gapPeqInv R clk key l xp a b t0 i_ptr j_ptr true false))) $$ [HI]
  · unfold gapPeqInv
    wp_for HI
    have Hlen2 := HPerm1.length
    have Hpivot := Hpart.1
    wp_if_destruct
    · list_elem L (sint.nat i_val) as xi
      wp_apply wp_gap_Less x R clk key L a i_val xp xi t (by word) (by word) Hpivot Hxi_lookup
        $$ [Hl Hc] as %r ⟨Hl, %tv, Hc, %Htv⟩
      · iframe; iexact Hs
      obtain ⟨Htv1, Htvt, Htvf⟩ := Htv
      cases r
      · bool_if'
        wp_auto
        wp_for_post
        iframe
        iexists L, (i_val + W64 1), j_val, tv
        iframe
        ipureintro
        refine ⟨by word, HPerm1, by omega, ?_, fun h => by simp at h, fun h => by simp at h⟩
        rw [show sint.nat (i_val + W64 1) = sint.nat i_val + 1 by word]
        exact gpeq_adv_i (gpeq_mono (D := t - t0) (by omega) Hpart) Hxi_lookup
          (by have := Htvf rfl; omega)
      · bool_if'
        isplitl []
        · itrivial
        iexists L, i_val, j_val, tv
        iframe
        ipureintro
        refine ⟨ij_bound, HPerm1, by omega, gpeq_mono (D := t - t0) (by omega) Hpart,
          fun _ => Or.inr ?_, fun h => by simp at h⟩
        intro xi' hxi'
        rw [Hxi_lookup] at hxi'; cases hxi'
        exact Htvt rfl
    · isplitl []
      · itrivial
      iexists L, i_val, j_val, t
      iframe
      ipureintro
      exact ⟨ij_bound, HPerm1, Ht, Hpart, fun _ => Or.inl (by omega), fun h => by simp at h⟩
  iintro %v ⟨%Hv, HI⟩
  subst Hv
  (try wp_auto)))

set_option hygiene false in
/-- `for i <= j && data.Less(a, j) { j-- }`. -/
macro "peq_loop2" : tactic => `(tactic| (
  wp_bind (App (App (App (Val doFor) _) _) _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
    gapPeqInv R clk key l xp a b t0 i_ptr j_ptr true true))) $$ [HI]
  · unfold gapPeqInv
    wp_for HI
    have Hlen2 := HPerm1.length
    have Hpivot := Hpart.1
    wp_if_destruct
    · list_elem L (sint.nat j_val) as xj
      wp_apply wp_gap_Less x R clk key L a j_val xp xj t (by word) (by word) Hpivot Hxj_lookup
        $$ [Hl Hc] as %r ⟨Hl, %tv, Hc, %Htv⟩
      · iframe; iexact Hs
      obtain ⟨Htv1, Htvt, Htvf⟩ := Htv
      cases r
      · bool_if
        isplitl []
        · itrivial
        iexists L, i_val, j_val, tv
        iframe
        ipureintro
        refine ⟨ij_bound, HPerm1, by omega, gpeq_mono (D := t - t0) (by omega) Hpart,
          fun _ => HBr1 rfl, fun _ => Or.inr ?_⟩
        intro xj' hxj'; rw [Hxj_lookup] at hxj'; cases hxj'
        have := Htvf rfl; omega
      · bool_if
        wp_auto
        wp_for_post
        iframe
        iexists L, i_val, (j_val - W64 1), tv
        iframe
        ipureintro
        have hk : sint.nat j_val = sint.nat (j_val - W64 1) + 1 := by word
        refine ⟨by word, HPerm1, by omega, ?_, fun _ => ?_, fun h => by simp at h⟩
        · rw [hk] at Hpart Hxj_lookup
          exact gpeq_adv_j (gpeq_mono (D := t - t0) (by omega) Hpart) Hxj_lookup (Htvt rfl)
        · rcases HBr1 rfl with h | h
          · left; word
          · right; exact h
    · isplitl []
      · itrivial
      iexists L, i_val, j_val, t
      iframe
      ipureintro
      exact ⟨ij_bound, HPerm1, Ht, Hpart, fun _ => HBr1 rfl, fun _ => Or.inl (by omega)⟩
  iintro %v ⟨%Hv, HI⟩
  subst Hv
  (try wp_auto)))

set_option hygiene false in
/-- `data.Swap(i, j); i++; j--`, re-establishing the invariant. -/
macro "peq_swap" : tactic => `(tactic| (
  have Hle : sint.Z i_val ≤ sint.Z j_val := by word
  list_elem L (sint.nat i_val) as xi
  have HBr1' := HBr1 rfl
  have HBr2' := HBr2 rfl
  wp_apply wp_gap_Swap x R clk key L i_val j_val xi xj (by word) (by word) Hxi_lookup
    Hxj_lookup $$ [Hl] as Hl
  · iframe; iexact Hs
  (try wp_auto)
  ihave HI : gapPeqInv R clk key l xp a b t0 i_ptr j_ptr false false $$ [Hl Hc i j]
  · unfold gapPeqInv
    iexists _, (i_val + W64 1), (j_val - W64 1), t
    iframe
    ipureintro
    have hk : sint.nat j_val = sint.nat (j_val - W64 1) + 1 := by word
    have hi1 : sint.nat (i_val + W64 1) = sint.nat i_val + 1 := by word
    refine ⟨by word, HPerm1.step _ _ _ _ (by word) (by word) (by word) (by word) Hxi_lookup
      Hxj_lookup, Ht, ?_, fun h => by simp at h, fun h => by simp at h⟩
    rw [hi1]
    rw [hk] at Hpart Hxj_lookup ⊢
    exact gpeq_swap Hpart (by word) (by word) Hxi_lookup Hxj_lookup
      (by rcases HBr1' with h | h
          · omega
          · exact h xi Hxi_lookup)
      (by rcases HBr2' with h | h
          · omega
          · exact h xj (by rw [hk]; exact Hxj_lookup))))

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.sort.Assumptions]

theorem sort.partitionEqual.wp_proofGap :
    EtcdGrove.sort.partitionEqual.gapSpec (GF := GF) (hG := hG) :=
    fun E x R clk key l a b pivot t0 => by
  wp_start as ⟨#Hs, Hl0, Hc, %Hab_bound⟩
  wp_auto
  list_elem l (sint.nat pivot) as xp
  list_elem l (sint.nat a) as xa0
  wp_apply wp_gap_Swap x R clk key l a pivot xa0 xp (by omega) (by omega)
    Hxa0_lookup Hxp_lookup $$ [$Hs $Hl0] as Hl
  (try wp_auto)
  ipersist a
  ipersist data
  ihave HI : gapPeqInv R clk key l xp a b t0 i_ptr j_ptr false false $$ [Hl Hc i j]
  · unfold gapPeqInv
    iexists _, _, _, t0
    iframe
    ipureintro
    refine ⟨by word, SwapsOn.single _ _ _ _ (by word) (by word) (by word) (by word)
      Hxa0_lookup Hxp_lookup, Int.le_refl _, ⟨?_, fun q z h1 h2 _ => by word,
      fun q z h1 h2 _ => by word⟩, fun h => by simp at h, fun h => by simp at h⟩
    by_cases h : sint.nat pivot = sint.nat a
    · rw [h, List.getElem?_set_self (by simp; word)]
      rw [h, Hxa0_lookup] at Hxp_lookup; exact Hxp_lookup
    · rw [List.getElem?_set_ne h, List.getElem?_set_self (by word)]
  wp_for
  peq_loop1
  peq_loop2
  unfold gapPeqInv
  iNamed HI
  have Hlen2 := HPerm1.length
  have Hpivot := Hpart.1
  list_elem L (sint.nat j_val) as xj
  (try wp_auto)
  wp_if_destruct
  · wp_for_post
    iapply HΦ
    iframe
    ipureintro
    refine ⟨Ht, HPerm1, by word, by word, fun P hP => ?_⟩
    rw [Hxp_lookup] at hP; cases hP
    exact gpeq_finish Hpart (by omega) (by word)
  · peq_swap
    wp_for_post
    unfold gapPeqInv
    simp only [Bool.false_eq_true]
    iframe

end proof

end EtcdGrove
end Perennial

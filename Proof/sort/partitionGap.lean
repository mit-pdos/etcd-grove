/-
`sort.partition` with a clock-reading `Less` (`sort.partition.gapSpec`, `Proof/sort/GapSpecs.lean`):
the loops of `partitionAnyLess.lean` (and of Perennial's `Perennial/Proof/sort/partition.lean`, whose
`br1`/`br2` flags record which inner loop has stopped), with `sortGap.gpart` as the order: the
pivot at `a`, `[a+1, i)` strictly below it (`true` answers), `(j, b)` within the slack above it
(`false` answers).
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

/-- `partition`'s loop invariant with a clock-reading `Less` (`br1`/`br2`: the first/second inner
loop has stopped, on an element the pivot is within the slack of, or strictly above). -/
def gapPartInv (R : List E → IProp GF) (clk : Int → IProp GF) (key : E → Int) (l : List E)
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
    "%Hpart" ∷ ⌜gpart key xp (t - t0) (sint.nat a) (sint.nat b) (sint.nat i_val)
                 (sint.nat j_val) L⌝ ∗
    "%HBr1" ∷ ⌜br1 = true → sint.Z i_val > sint.Z j_val ∨
                 ∀ xi, L[sint.nat i_val]? = some xi → key xp ≤ key xi + (t - t0)⌝ ∗
    "%HBr2" ∷ ⌜br2 = true → sint.Z i_val > sint.Z j_val ∨
                 ∀ xj, L[sint.nat j_val]? = some xj → key xj < key xp⌝)

end defs

end sortGap

set_option hygiene false in
/-- `for i <= j && data.Less(i, a) { i++ }`. -/
macro "gap_loop1" : tactic => `(tactic| (
  wp_bind (App (App (App (Val doFor) _) _) _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
    gapPartInv R clk key l xp a b t0 i_ptr j_ptr true false))) $$ [HI]
  · unfold gapPartInv
    wp_for HI
    have Hlen2 := HPerm1.length
    have Hpivot := Hpart.1
    wp_if_destruct
    · list_elem L (sint.nat i_val) as xi
      wp_apply wp_gap_Less x R clk key L i_val a xi xp t (by word) (by word) Hxi_lookup Hpivot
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
        refine ⟨ij_bound, HPerm1, by omega, gpart_mono (D := t - t0) (by omega) Hpart,
          fun _ => Or.inr ?_, fun h => by simp at h⟩
        intro xi' hxi'
        rw [Hxi_lookup] at hxi'; cases hxi'
        have := Htvf rfl; omega
      · bool_if
        wp_auto
        wp_for_post
        iframe
        iexists L, (i_val + W64 1), j_val, tv
        iframe
        ipureintro
        refine ⟨by word, HPerm1, by omega, ?_, fun h => by simp at h, fun h => by simp at h⟩
        rw [show sint.nat (i_val + W64 1) = sint.nat i_val + 1 by word]
        exact gpart_mono (D := t - t0) (by omega) (gpart_adv_i Hpart Hxi_lookup (Htvt rfl))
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
/-- `for i <= j && !data.Less(j, a) { j-- }`. -/
macro "gap_loop2" : tactic => `(tactic| (
  wp_bind (App (App (App (Val doFor) _) _) _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
    gapPartInv R clk key l xp a b t0 i_ptr j_ptr true true))) $$ [HI]
  · unfold gapPartInv
    wp_for HI
    have Hlen2 := HPerm1.length
    have Hpivot := Hpart.1
    wp_if_destruct
    · list_elem L (sint.nat j_val) as xj
      wp_apply wp_gap_Less x R clk key L j_val a xj xp t (by word) (by word) Hxj_lookup Hpivot
        $$ [Hl Hc] as %r ⟨Hl, %tv, Hc, %Htv⟩
      · iframe; iexact Hs
      obtain ⟨Htv1, Htvt, Htvf⟩ := Htv
      cases r
      · bool_if'
        wp_auto
        wp_for_post
        iframe
        iexists L, i_val, (j_val - W64 1), tv
        iframe
        ipureintro
        have hk : sint.nat j_val = sint.nat (j_val - W64 1) + 1 := by word
        refine ⟨by word, HPerm1, by omega, ?_, fun _ => ?_, fun h => by simp at h⟩
        · rw [hk] at Hpart Hxj_lookup
          exact gpart_adv_j (gpart_mono (D := t - t0) (by omega) Hpart) Hxj_lookup
            (by have := Htvf rfl; omega)
        · rcases HBr1 rfl with h | h
          · left; word
          · right; intro xi hxi; have := h xi hxi; omega
      · bool_if'
        isplitl []
        · itrivial
        iexists L, i_val, j_val, tv
        iframe
        ipureintro
        refine ⟨ij_bound, HPerm1, by omega, gpart_mono (D := t - t0) (by omega) Hpart,
          fun _ => ?_, fun _ => Or.inr ?_⟩
        · rcases HBr1 rfl with h | h
          · left; exact h
          · right; intro xi hxi; have := h xi hxi; omega
        · intro xj' hxj'; rw [Hxj_lookup] at hxj'; cases hxj'; exact Htvt rfl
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
/-- After the two inner loops: destruct the invariant. -/
macro "gap_load_j" : tactic => `(tactic| (
  unfold gapPartInv
  iNamed HI
  have Hlen2 := HPerm1.length
  have Hpivot := Hpart.1
  list_elem L (sint.nat j_val) as xj
  (try wp_auto)))

set_option hygiene false in
/-- `data.Swap(j, a); return j, ...`. -/
macro "gap_finish" : tactic => `(tactic| (
  wp_apply wp_gap_Swap x R clk key L j_val a xj xp (by word) (by word) Hxj_lookup Hpivot
    $$ [Hl] as Hl
  · iframe; iexact Hs
  (try wp_auto)
  iapply HΦ
  iframe
  ipureintro
  refine ⟨Ht, HPerm1.step _ _ _ _ (by word) (by word) (by word) (by word) Hxj_lookup Hpivot,
    by word, by word, fun P hP => ?_⟩
  rw [Hxp_lookup] at hP; cases hP
  exact gpart_finish Hpart (by word) (by word) Hxj_lookup))

set_option hygiene false in
/-- `data.Swap(i, j); i++; j--`, re-establishing the invariant. -/
macro "gap_swap" : tactic => `(tactic| (
  have Hle : sint.Z i_val ≤ sint.Z j_val := by word
  list_elem L (sint.nat i_val) as xi
  have HBr1' := HBr1 rfl
  have HBr2' := HBr2 rfl
  wp_apply wp_gap_Swap x R clk key L i_val j_val xi xj (by word) (by word) Hxi_lookup
    Hxj_lookup $$ [Hl] as Hl
  · iframe; iexact Hs
  (try wp_auto)
  ihave HI : gapPartInv R clk key l xp a b t0 i_ptr j_ptr false false $$ [Hl Hc i j]
  · unfold gapPartInv
    iexists _, (i_val + W64 1), (j_val - W64 1), t
    iframe
    ipureintro
    have hk : sint.nat j_val = sint.nat (j_val - W64 1) + 1 := by word
    have hi1 : sint.nat (i_val + W64 1) = sint.nat i_val + 1 := by word
    refine ⟨by word, HPerm1.step _ _ _ _ (by word) (by word) (by word) (by word) Hxi_lookup
      Hxj_lookup, Ht, ?_, fun h => by simp at h, fun h => by simp at h⟩
    rw [hi1]
    rw [hk] at Hpart Hxj_lookup ⊢
    exact gpart_swap Hpart (by word) (by word) Hxi_lookup Hxj_lookup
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

theorem sort.partition.wp_proofGap :
    EtcdGrove.sort.partition.gapSpec (GF := GF) (hG := hG) :=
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
  ihave HI : gapPartInv R clk key l xp a b t0 i_ptr j_ptr false false $$ [Hl Hc i j]
  · unfold gapPartInv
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
  gap_loop1
  gap_loop2
  gap_load_j
  wp_if_destruct
  · gap_finish
  · gap_swap
    clear Hpart HPerm1 Ht HBr1 HBr2 HBr1' HBr2' Hlen2 Hxi_lookup Hxj_lookup ij_bound Hif Hle
      Hpivot L i_val j_val xi xj
    wp_for
    gap_loop1
    gap_loop2
    gap_load_j
    wp_if_destruct
    · wp_for_post
      gap_finish
    · gap_swap
      wp_for_post
      unfold gapPartInv
      simp only [Bool.false_eq_true]
      iframe

end proof

end EtcdGrove
end Perennial

/-
`sort.pdqsort` with a clock-reading `Less` (`sort.pdqsort.gapSpec`, `Proof/sort/GapSpecs.lean`):
the proof of `pdqsortAnyLess.lean` (Löb induction for the recursive calls, the outer loop's
invariant, the joins after each `if`), the invariant `pdqsort`'s global one: the current range
`[a, b)` one of the unsorted ranges, every other pair within `t − T0` (`notes/sort-gap-proof.md`).
Each step's pure part is a lemma of `NearOrder.lean`: `pdq_range` (an order-free helper),
`pdq_done` (`insertionSort`, `heapSort`), `pdq_split` (`partition`), `nearW_undone_peq`
(`partitionEqual`), `nearW_undone_done` (`partialInsertionSort` returning `true`).
-/
module

public import Proof.sort.GapSpecs
public import Proof.sort.AnyLessBasics
public import Spec.sort.choosePivotAnyLess

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std
open sortAny sortGap

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.sort.Assumptions]

theorem sort.pdqsort.wp_proofGap
    (wp_insertionSort : EtcdGrove.sort.insertionSort.gapSpec (GF := GF) (hG := hG))
    (wp_heapSort : EtcdGrove.sort.heapSort.gapSpec (GF := GF) (hG := hG))
    (wp_breakPatterns : EtcdGrove.sort.breakPatterns.rangeSpec (GF := GF) (hG := hG))
    (wp_choosePivot : EtcdGrove.sort.choosePivot.anyLessSpec (GF := GF) (hG := hG))
    (wp_reverseRange : EtcdGrove.sort.reverseRange.rangeSpec (GF := GF) (hG := hG))
    (wp_partialInsertionSort :
      EtcdGrove.sort.partialInsertionSort.gapSpec (GF := GF) (hG := hG))
    (wp_partitionEqual : EtcdGrove.sort.partitionEqual.gapSpec (GF := GF) (hG := hG))
    (wp_partition : EtcdGrove.sort.partition.gapSpec (GF := GF) (hG := hG)) :
    EtcdGrove.sort.pdqsort.gapSpec (GF := GF) (hG := hG) :=
    fun E x R clk key l a b limit U t0 T0 => by
  iloeb as IH generalizing %l %a %b %limit %U %t0
  irevert IH
  iapply anyHide_intro
  iintro #IH
  wp_start as ⟨#Hs, Hl, Hc, %Hab_bound⟩
  obtain ⟨Hb1, Hb2, Hb3, Hb4, HT, HU, Hsep0, HG0⟩ := Hab_bound
  wp_auto
  -- the outer loop's invariant
  ihave HI : (∃ (a_val b_val limit : w64) (bl1 bl2 : Bool) (L : List E) (t : Int),
      "a" ∷ a_ptr ↦ a_val ∗
      "b" ∷ b_ptr ↦ b_val ∗
      "limit" ∷ limit_ptr ↦ limit ∗
      "wasPartitioned" ∷ wasPartitioned_ptr ↦ bl1 ∗
      "wasBalanced" ∷ wasBalanced_ptr ↦ bl2 ∗
      "Hl" ∷ R L ∗
      "Hc" ∷ clk t ∗
      "%ab_range" ∷ ⌜0 ≤ sint.Z a_val ∧ sint.Z a_val ≤ sint.Z b_val ∧
        sint.Z b_val ≤ l.length⌝ ∗
      "%HPerm1" ∷ ⌜l.Perm L⌝ ∗
      "%HG1" ∷ ⌜t0 ≤ t ∧ USep (sint.nat a_val) (sint.nat b_val) U ∧
        nearW key (undoneW ((sint.nat a_val, sint.nat b_val) :: U)) (t - T0) L⌝ : IProp GF)
      $$ [a b limit Hl Hc wasPartitioned wasBalanced]
  · iexists a, b, limit, true, true, l, t0
    iframe
    ipureintro
    exact ⟨⟨by omega, by omega, by omega⟩, List.Perm.refl _, Int.le_refl _, Hsep0, HG0⟩
  wp_for HI
  have Hlen1 := HPerm1.length_eq
  obtain ⟨Ht1, Hsep1, HGL1⟩ := HG1
  have HT1 : T0 ≤ t := by omega
  wp_if_destruct
  · -- falls to insertionSort
    wp_apply wp_insertionSort E x R clk key L a_val b_val t $$ [Hl Hc]
      with %L' %t' ⟨Hl, Hc, %HP'⟩
    · iframe Hl; iframe Hc; iframe #; ipureintro; word
    obtain ⟨Ht', Hsw', Hn'⟩ := HP'
    wp_for_post
    iapply HΦ
    iframe
    ipureintro
    exact ⟨by omega, HPerm1.trans Hsw'.perm, pdq_done HU Hsep1 HT1 HGL1 Hsw' Ht' Hn'⟩
  wp_if_destruct
  · -- falls to heapSort
    wp_apply wp_heapSort E x R clk key L a_val b_val t $$ [Hl Hc]
      with %L' %t' ⟨Hl, Hc, %HP'⟩
    · iframe Hl; iframe Hc; iframe #; ipureintro; word
    obtain ⟨Ht', Hsw', Hn'⟩ := HP'
    wp_for_post
    iapply HΦ
    iframe
    ipureintro
    exact ⟨by omega, HPerm1.trans Hsw'.perm, pdq_done HU Hsep1 HT1 HGL1 Hsw' Ht' Hn'⟩
  -- pattern breaking
  wp_bind (if: _ then _ else _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (limit : w64) (L : List E) (t2 : Int),
      "a" ∷ a_ptr ↦ a_val ∗
      "b" ∷ b_ptr ↦ b_val ∗
      "data" ∷ data_ptr ↦ GoInterface.ok x ∗
      "limit" ∷ limit_ptr ↦ limit ∗
      "Hl" ∷ R L ∗
      "Hc" ∷ clk t2 ∗
      "%HPerm2" ∷ ⌜l.Perm L ∧ t ≤ t2 ∧
        nearW key (undoneW ((sint.nat a_val, sint.nat b_val) :: U)) (t2 - T0) L⌝)))
      $$ [a b data limit Hl Hc]
  · cases bl2
    · simp only [Bool.not_false]
      wp_auto
      ihave #Hany : sorterAnySpec x (withClk R clk t) $$ []
      · iapply sorterGap_any; iexact Hs
      ihave Hw : withClk R clk t L $$ [Hl Hc]
      · unfold withClk; iframe; ipureintro; omega
      wp_apply wp_breakPatterns E x (withClk R clk t) L a_val b_val $$ [Hw] with %L2 ⟨Hw, %HP2⟩
      · iframe Hw; iframe #; ipureintro; word
      unfold withClk
      icases Hw with ⟨Hl, %t2, Hc, %Ht2⟩
      isplitr
      · ipureintro; first | rfl | trivial
      iexists _, L2, t2
      iframe
      ipureintro
      exact ⟨HPerm1.trans HP2.perm, Ht2, pdq_range HU Hsep1 HGL1 HP2 Ht2⟩
    · simp only [Bool.not_true]
      wp_auto
      isplitr
      · ipureintro; first | rfl | trivial
      iexists _, L, t
      iframe
      ipureintro
      exact ⟨HPerm1, Int.le_refl _, HGL1⟩
  iintro %v ⟨%Hv, %limit1, %L2, %t2, Hpost⟩
  subst Hv
  iNamed Hpost
  obtain ⟨HPerm2, Ht2, HGL2⟩ := HPerm2
  clear HPerm1 Hlen1 HGL1
  have Hlen2 := HPerm2.length_eq
  wp_auto
  ihave #Hany : sorterAnySpec x (withClk R clk t2) $$ []
  · iapply sorterGap_any; iexact Hs
  ihave Hw : withClk R clk t2 L2 $$ [Hl Hc]
  · unfold withClk; iframe; ipureintro; omega
  wp_apply wp_choosePivot E x (withClk R clk t2) L2 a_val b_val $$ [Hw]
    with %r %hint ⟨Hw, %Hrbound⟩
  · iframe Hw; iframe #; ipureintro; word
  unfold withClk
  icases Hw with ⟨Hl, %t2', Hc, %Ht2'⟩
  -- reverse a decreasing range
  wp_bind (if: _ then _ else _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
      ∃ (L : List E) (hint : _root_.Perennial.sort.sortedHint) (r : w64) (t3 : Int),
      "a" ∷ a_ptr ↦ a_val ∗
      "b" ∷ b_ptr ↦ b_val ∗
      "data" ∷ data_ptr ↦ GoInterface.ok x ∗
      "hint" ∷ hint_ptr ↦ hint ∗
      "pivot" ∷ pivot_ptr ↦ r ∗
      "Hl" ∷ R L ∗
      "Hc" ∷ clk t3 ∗
      "%HPerm3" ∷ ⌜l.Perm L ∧ t ≤ t3 ∧
        nearW key (undoneW ((sint.nat a_val, sint.nat b_val) :: U)) (t3 - T0) L⌝ ∗
      "%rrange" ∷ ⌜sint.Z a_val ≤ sint.Z r ∧ sint.Z r < sint.Z b_val⌝)))
      $$ [a b data hint pivot Hl Hc]
  · try simp only [_root_.Perennial.sort.decreasingHint, _root_.Perennial.sort.increasingHint]
    wp_pures
    wp_if_destruct
    · ihave #Hany' : sorterAnySpec x (withClk R clk t2') $$ []
      · iapply sorterGap_any; iexact Hs
      ihave Hw : withClk R clk t2' L2 $$ [Hl Hc]
      · unfold withClk; iframe; ipureintro; omega
      wp_apply wp_reverseRange E x (withClk R clk t2') L2 a_val b_val $$ [Hw] with %L3 ⟨Hw, %HP3⟩
      · iframe Hw; iframe #; ipureintro; word
      unfold withClk
      icases Hw with ⟨Hl, %t3, Hc, %Ht3⟩
      isplitr
      · ipureintro; first | rfl | trivial
      iexists L3, _, _, t3
      iframe
      ipureintro
      exact ⟨⟨HPerm2.trans HP3.perm, by omega, pdq_range HU Hsep1 HGL2 HP3 (by omega)⟩, by word⟩
    · isplitr
      · ipureintro; first | rfl | trivial
      iexists L2, _, _, t2'
      iframe
      ipureintro
      exact ⟨⟨HPerm2, by omega, nearW_undone_mono HGL2 (by omega)⟩, Hrbound⟩
  iintro %v ⟨%Hv, %L3, %hint3, %r3, %t3, Hpost⟩
  subst Hv
  iNamed Hpost
  obtain ⟨HPerm3, Ht3, HGL3⟩ := HPerm3
  clear HPerm2 Hlen2 Hrbound HGL2
  have Hlen3 := HPerm3.length_eq
  wp_auto
  -- partial insertion sort if the slice looks sorted
  wp_bind (if: _ then _ else _)
  iapply (wp_wand (Φ := fun v => iprop(∃ (L4 : List E) (t4 : Int),
      "a" ∷ a_ptr ↦ a_val ∗
      "b" ∷ b_ptr ↦ b_val ∗
      "data" ∷ data_ptr ↦ GoInterface.ok x ∗
      "hint" ∷ hint_ptr ↦ hint3 ∗
      "pivot" ∷ pivot_ptr ↦ r3 ∗
      "wasPartitioned" ∷ wasPartitioned_ptr ↦ bl1 ∗
      "wasBalanced" ∷ wasBalanced_ptr ↦ bl2 ∗
      "Hl" ∷ R L4 ∗
      "Hc" ∷ clk t4 ∗
      "%HPerm4" ∷ ⌜l.Perm L4 ∧ t ≤ t4⌝ ∗
      "%Hpost4" ∷ ⌜(v = returnVal #() ∧ nearW key (undoneW U) (t4 - T0) L4) ∨
        (v = executeVal ∧
          nearW key (undoneW ((sint.nat a_val, sint.nat b_val) :: U)) (t4 - T0) L4)⌝)))
      $$ [a b data hint pivot Hl Hc wasPartitioned wasBalanced]
  · try simp only [_root_.Perennial.sort.increasingHint]
    cases bl2
    · wp_auto
      iexists L3, t3; iframe; ipureintro
      refine ⟨⟨HPerm3, Ht3⟩, ?_⟩
      first | exact Or.inr ⟨rfl, HGL3⟩ | exact Or.inr ⟨trivial, HGL3⟩ | simp [HGL3]
    cases bl1
    · wp_auto
      iexists L3, t3; iframe; ipureintro
      refine ⟨⟨HPerm3, Ht3⟩, ?_⟩
      first | exact Or.inr ⟨rfl, HGL3⟩ | exact Or.inr ⟨trivial, HGL3⟩ | simp [HGL3]
    wp_auto
    wp_if_destruct
    · wp_apply wp_partialInsertionSort E x R clk key L3 a_val b_val U t3 T0 $$ [Hl Hc]
        with %L4 %bl %t4 ⟨Hl, Hc, %HP4⟩
      · iframe Hl; iframe Hc; iframe #; ipureintro
        exact ⟨by word, by word, by word, by word, by omega, UDisjoint_cons HU Hsep1, HGL3⟩
      obtain ⟨Ht4, Hsw4, HGL4, Hdone4⟩ := HP4
      cases bl
      · wp_auto
        iexists L4, t4; iframe; ipureintro
        refine ⟨⟨HPerm3.trans Hsw4.perm, by omega⟩, ?_⟩
        first | exact Or.inr ⟨rfl, HGL4⟩ | exact Or.inr ⟨trivial, HGL4⟩ | simp [HGL4]
      · wp_auto
        iexists L4, t4; iframe; ipureintro
        refine ⟨⟨HPerm3.trans Hsw4.perm, by omega⟩, ?_⟩
        have Hfin := nearW_undone_done HGL4 (Hdone4 rfl)
        first | exact Or.inl ⟨rfl, Hfin⟩ | exact Or.inl ⟨trivial, Hfin⟩ | simp [Hfin]
    · iexists L3, t3; iframe; ipureintro
      refine ⟨⟨HPerm3, Ht3⟩, ?_⟩
      first | exact Or.inr ⟨rfl, HGL3⟩ | exact Or.inr ⟨trivial, HGL3⟩ | simp [HGL3]
  iintro %v ⟨%L4, %t4, Hpost⟩
  iNamed Hpost
  obtain ⟨HPerm4, Ht4⟩ := HPerm4
  rcases Hpost4 with ⟨Hv, HGL4⟩ | ⟨Hv, HGL4⟩
  · subst Hv
    wp_auto
    wp_for_post
    iapply HΦ
    iframe
    ipureintro
    exact ⟨by omega, HPerm4, HGL4⟩
  subst Hv
  have Hlen4 := HPerm4.length_eq
  clear HPerm3 Hlen3 HGL3
  wp_auto
  -- the pivot is not greater than its predecessor: partition equal elements
  wp_bind (if: _ then _ else _)
  iapply (wp_wand (Φ := fun v => iprop(∃ (L5 : List E) (new_a : w64) (t5 : Int),
      "a" ∷ a_ptr ↦ new_a ∗
      "b" ∷ b_ptr ↦ b_val ∗
      "data" ∷ data_ptr ↦ GoInterface.ok x ∗
      "pivot" ∷ pivot_ptr ↦ r3 ∗
      "Hl" ∷ R L5 ∗
      "Hc" ∷ clk t5 ∗
      "%ab_range5" ∷ ⌜0 ≤ sint.Z new_a ∧ sint.Z new_a ≤ sint.Z b_val ∧
        sint.Z b_val ≤ l.length⌝ ∗
      "%HPerm5" ∷ ⌜l.Perm L5 ∧ t4 ≤ t5 ∧ USep (sint.nat new_a) (sint.nat b_val) U ∧
        nearW key (undoneW ((sint.nat new_a, sint.nat b_val) :: U)) (t5 - T0) L5⌝ ∗
      "%Hpost5" ∷ ⌜v = continueVal ∨ (v = executeVal ∧ new_a = a_val)⌝)))
      $$ [a b data pivot Hl Hc]
  · wp_if_destruct
    · list_elem L4 (sint.nat (a_val - W64 1)) as xa
      list_elem L4 (sint.nat r3) as xr
      wp_apply wp_gap_Less x R clk key L4 (a_val - W64 1) r3 xa xr t4 (by word) (by word)
        Hxa_lookup Hxr_lookup $$ [$Hs $Hl $Hc] as %c ⟨Hl, %tv, Hc, %Htv⟩
      obtain ⟨Htv1, Htvt, Htvf⟩ := Htv
      cases c
      case true =>
        (try wp_auto)
        (try bool_if)
        iexists L4, a_val, tv
        iframe
        ipureintro
        refine ⟨⟨by word, by word, by word⟩, ⟨HPerm4, Htv1, Hsep1,
          nearW_undone_mono HGL4 (by omega)⟩, ?_⟩
        first | exact Or.inr ⟨rfl, rfl⟩ | exact Or.inr ⟨trivial, rfl⟩
      case false =>
        (try wp_auto)
        (try bool_if)
        wp_apply wp_partitionEqual E x R clk key L4 a_val b_val r3 tv $$ [Hl Hc]
          with %L5 %new_a %t5 ⟨Hl, Hc, %HP5⟩
        · iframe Hl; iframe Hc; iframe #; ipureintro; word
        obtain ⟨Ht5, Hsw5, Hr1, Hr2, Hord5⟩ := HP5
        obtain ⟨Hle5, Hgt5⟩ := Hord5 xr Hxr_lookup
        have ha1 : sint.nat a_val = sint.nat (a_val - W64 1) + 1 := by word
        have Hsep1' := Hsep1
        have HGL4' := HGL4
        have Hsw5' := Hsw5
        rw [ha1] at Hsep1' HGL4' Hsw5' Hle5
        have Hpeq := nearW_undone_peq (D := t4 - T0) (g := tv - t4) (e := t5 - tv) HU Hsep1'
          (by omega) (by omega) (by omega) HGL4' Hxa_lookup (Htvf rfl) Hsw5' (by word)
          (by word) Hle5 Hgt5
        iexists L5, new_a, t5
        iframe
        ipureintro
        refine ⟨⟨by word, by word, by word⟩, ⟨HPerm4.trans Hsw5.perm, by omega,
          USep_sub Hsep1 (by word) (Nat.le_refl _), ?_⟩, Or.inl rfl⟩
        have he : t5 - T0 = t4 - T0 + (tv - t4) + (t5 - tv) := by omega
        rw [he]; exact Hpeq
    · iexists L4, a_val, t4
      iframe
      ipureintro
      refine ⟨⟨by word, by word, by word⟩, ⟨HPerm4, Int.le_refl _, Hsep1, HGL4⟩, ?_⟩
      first | exact Or.inr ⟨rfl, rfl⟩ | exact Or.inr ⟨trivial, rfl⟩
  iintro %v ⟨%L5, %new_a, %t5, Hpost⟩
  iNamed Hpost
  obtain ⟨HPerm5, Ht5, Hsep5, HGL5⟩ := HPerm5
  rcases Hpost5 with Hv | ⟨Hv, Hnew_a⟩
  · -- `continue` after partitioning out the elements equal to the pivot
    subst Hv
    wp_auto
    wp_for_post
    iframe
    iexists new_a, b_val, limit1, bl1, bl2, L5, t5
    iframe
    ipureintro
    exact ⟨ab_range5, HPerm5, by omega, Hsep5, HGL5⟩
  subst Hv
  subst new_a
  clear HPerm4 Hlen4 HGL4 ab_range5
  have Hlen5 := HPerm5.length_eq
  wp_auto
  list_elem L5 (sint.nat r3) as xp
  wp_apply wp_partition E x R clk key L5 a_val b_val r3 t5 $$ [Hl Hc]
    with %L6 %bl %r1 %t6 ⟨Hl, Hc, %HP6⟩
  · iframe Hl; iframe Hc; iframe #; ipureintro; word
  obtain ⟨Ht6, Hsw6, Hr1, Hr2, Hord6⟩ := HP6
  obtain ⟨HP6, Hlt6, Hge6⟩ := Hord6 xp Hxp_lookup
  have HPerm6 := HPerm5.trans Hsw6.perm
  have Hlen6 := HPerm6.length_eq
  have HT5 : T0 ≤ t5 := by omega
  have Hsplit := pdq_split HU Hsep5 HT5 HGL5 Hsw6 Ht6 (by word) (by word) HP6 Hlt6 Hge6
  have hr1 : sint.nat (r1 + W64 1) = sint.nat r1 + 1 := by word
  -- (unhidden before the pure steps of the `if`, which strip its `▷`)
  irevert IH
  iapply anyHide_elim
  iintro #IH
  wp_if_destruct
  · -- recurse on the (smaller) left part
    rw [func_unfold]
    wp_apply IH $$ %L6 %a_val %r1 %limit1 %((sint.nat r1 + 1, sint.nat b_val) :: U) %t6
      [Hl Hc] with %L7 %t7 ⟨Hl, Hc, %HP7⟩
    · iframe Hl; iframe Hc; iframe #; ipureintro
      exact ⟨by word, by word, by word, by word, by omega,
        UDisjoint_cons HU (USep_sub Hsep5 (by word) (Nat.le_refl _)),
        USep_cons (USep_sub Hsep5 (Nat.le_refl _) (by word)) (Or.inl (by omega)), Hsplit⟩
    obtain ⟨Ht7, HPerm7, HGL7⟩ := HP7
    wp_for_post
    iframe
    iexists (r1 + W64 1), b_val, limit1, bl, _, L7, t7
    iframe
    ipureintro
    refine ⟨⟨by word, by word, by word⟩, HPerm6.trans HPerm7, by omega, ?_, ?_⟩
    · rw [hr1]; exact USep_sub Hsep5 (by word) (Nat.le_refl _)
    · rw [hr1]; exact HGL7
  · -- recurse on the (smaller) right part
    rw [func_unfold]
    wp_apply IH $$ %L6 %(r1 + W64 1) %b_val %limit1 %((sint.nat a_val, sint.nat r1) :: U) %t6
      [Hl Hc] with %L7 %t7 ⟨Hl, Hc, %HP7⟩
    · iframe Hl; iframe Hc; iframe #; ipureintro
      refine ⟨by word, by word, by word, by word, by omega,
        UDisjoint_cons HU (USep_sub Hsep5 (Nat.le_refl _) (by word)), ?_, ?_⟩
      · rw [hr1]
        exact USep_cons (USep_sub Hsep5 (by word) (Nat.le_refl _)) (Or.inr (by omega))
      · rw [hr1]; exact nearW_undone_comm Hsplit
    obtain ⟨Ht7, HPerm7, HGL7⟩ := HP7
    wp_for_post
    iframe
    iexists a_val, r1, limit1, bl, _, L7, t7
    iframe
    ipureintro
    exact ⟨⟨by word, by word, by word⟩, HPerm6.trans HPerm7, by omega,
      USep_sub Hsep5 (Nat.le_refl _) (by word), HGL7⟩

end proof

end EtcdGrove
end Perennial

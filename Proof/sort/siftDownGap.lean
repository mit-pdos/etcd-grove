/-
`sort.siftDown` with a clock-reading `Less` (`sort.siftDown.gapSpec`, `Proof/sort/GapSpecs.lean`):
`siftDownAnyLess.lean`'s loop, with the heap within `t − T` but for the current root
(`sortGap.heapOn`), kept by `sift_swap` and ended by `sift_leaf`/`sift_stop`
(`Proof/sort/HeapNear.lean`).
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

theorem siftDown_child_arith' (root hi : w64) (h0 : 0 ≤ sint.Z root) (h : sint.Z root < sint.Z hi)
    (h2 : sint.Z hi ≤ 2 ^ 62) :
    sint.Z (W64 2 * root + W64 1) = 2 * sint.Z root + 1 := by
  word

theorem sort.siftDown.wp_proofGap :
    EtcdGrove.sort.siftDown.gapSpec (GF := GF) (hG := hG) :=
    fun E x R clk key l lo hi first t0 T => by
  wp_start as ⟨#Hs, Hl, Hc, %Hb⟩
  obtain ⟨Hb1, Hb2, Hb3, Hb4, Hb5, Hb6, HT, Hheap0⟩ := Hb
  wp_auto
  ihave HI : (∃ (root_val : w64) (L : List E) (t : Int),
      "root" ∷ root_ptr ↦ root_val ∗
      "Hl" ∷ R L ∗
      "Hc" ∷ clk t ∗
      "%Hr" ∷ ⌜sint.Z lo ≤ sint.Z root_val ∧ sint.Z root_val ≤ sint.Z hi ∧
        sint.Z root_val < 2 ^ 62 ∧
        SwapsOn (sint.nat first + sint.nat lo) (sint.nat first + sint.nat hi) l L ∧ t0 ≤ t ∧
        heapOn key (t - T) (sint.nat first) (sint.nat lo) (sint.nat hi)
          (· = sint.nat root_val) L⌝ : IProp GF)
      $$ [root Hl Hc]
  · iexists lo, l, t0
    iframe
    ipureintro
    exact ⟨by word, by word, by word, .refl _, Int.le_refl _, Hheap0⟩
  wp_for HI
  obtain ⟨Hr1, Hr2, Hr3, HP, Ht, Hheap⟩ := Hr
  have HL := HP.length
  wp_if_destruct
  · -- `child ≥ hi`: break
    wp_for_post
    iapply HΦ
    iframe
    ipureintro
    exact ⟨Ht, HP, sift_leaf Hheap (by word)⟩
  · have hc : sint.Z (W64 2 * root_val + W64 1) = 2 * sint.Z root_val + 1 :=
      siftDown_child_arith' root_val (W64 (2 ^ 62)) (by omega) (by word) (by word)
    have hch : 2 * sint.Z root_val + 1 < sint.Z hi := by omega
    wp_join iprop(∃ (c : w64) (t' : Int),
        "child" ∷ child_ptr ↦ c ∗
        "Hl" ∷ R L ∗
        "Hc" ∷ clk t' ∗
        "first" ∷ first_ptr ↦ first ∗
        "data" ∷ data_ptr ↦ (GoInterface.ok x : GoInterface) ∗
        "%Hsel" ∷ ⌜sint.Z root_val < sint.Z c ∧ sint.Z c < sint.Z hi ∧ t ≤ t' ∧
          siftChoice key (t' - t) (sint.nat first) (sint.nat hi) (sint.nat root_val)
            (sint.nat c) L⌝)
      with [child Hl Hc first data] as ⟨%c, %t', child, Hl, Hc, first, data, %Hsel⟩
    · list_elem L (sint.nat (first + (W64 2 * root_val + W64 1))) as xl
      list_elem L (sint.nat (first + (W64 2 * root_val + W64 1) + W64 1)) as xr
      wp_apply wp_gap_Less x R clk key L _ _ xl xr t (by word) (by word) Hxl_lookup Hxr_lookup
        $$ [$Hs $Hl $Hc] as %r1 ⟨Hl, %tv, Hc, %Htv⟩
      obtain ⟨Htv1, Htvt, Htvf⟩ := Htv
      have e1 : sint.nat (first + (W64 2 * root_val + W64 1)) =
          sint.nat first + (2 * sint.nat root_val + 1) := by word
      have e2 : sint.nat (first + (W64 2 * root_val + W64 1) + W64 1) =
          sint.nat first + (2 * sint.nat root_val + 2) := by word
      rw [e1] at Hxl_lookup
      rw [e2] at Hxr_lookup
      cases r1
      · (try bool_if)
        wp_auto
        wp_join_done
        iexists _, tv
        iframe
        ipureintro
        refine ⟨by word, by word, Htv1, ?_⟩
        have ec : sint.nat (W64 2 * root_val + W64 1) = 2 * sint.nat root_val + 1 := by word
        rw [ec]
        refine ⟨Or.inl rfl, by word, fun s y z hs hsc hsh hy hz => ?_⟩
        have hs2 : s = 2 * sint.nat root_val + 2 := by omega
        subst hs2
        rw [Hxr_lookup] at hy; cases hy
        rw [Hxl_lookup] at hz; cases hz
        exact Htvf rfl
      · (try bool_if)
        wp_auto
        wp_join_done
        iexists _, tv
        iframe
        ipureintro
        refine ⟨by word, by word, Htv1, ?_⟩
        have ec : sint.nat (W64 2 * root_val + W64 1 + W64 1) = 2 * sint.nat root_val + 2 := by
          word
        rw [ec]
        refine ⟨Or.inr rfl, by word, fun s y z hs hsc hsh hy hz => ?_⟩
        have hs2 : s = 2 * sint.nat root_val + 1 := by omega
        subst hs2
        rw [Hxl_lookup] at hy; cases hy
        rw [Hxr_lookup] at hz; cases hz
        have := Htvt rfl
        omega
    · iexists _, t
      iframe
      ipureintro
      refine ⟨by word, by word, Int.le_refl _, ?_⟩
      have ec : sint.nat (W64 2 * root_val + W64 1) = 2 * sint.nat root_val + 1 := by word
      rw [ec]
      exact ⟨Or.inl rfl, by word, fun s y z hs hsc hsh _ _ => by word⟩
    obtain ⟨Hc1, Hc2, Htt, Hch⟩ := Hsel
    list_elem L (sint.nat (first + root_val)) as xrt
    list_elem L (sint.nat (first + c)) as xc
    wp_apply wp_gap_Less x R clk key L _ _ xrt xc t' (by word) (by word) Hxrt_lookup Hxc_lookup
      $$ [$Hs $Hl $Hc] as %r2 ⟨Hl, %tv, Hc, %Htv⟩
    obtain ⟨Htv1, Htvt, Htvf⟩ := Htv
    have er : sint.nat (first + root_val) = sint.nat first + sint.nat root_val := by word
    have ec : sint.nat (first + c) = sint.nat first + sint.nat c := by word
    have Hxrt' := Hxrt_lookup
    have Hxc' := Hxc_lookup
    rw [er] at Hxrt'
    rw [ec] at Hxc'
    cases r2
    · (try bool_if)
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
      ipureintro
      refine ⟨by omega, HP, ?_⟩
      have := sift_stop Hheap (by word) Hch Hxrt' Hxc' (Htvf rfl) (by omega) (by omega)
        (by omega)
      exact heapOn_D this (by omega)
    · (try bool_if)
      wp_auto
      wp_apply wp_gap_Swap x R clk key L _ _ xrt xc (by word) (by word) Hxrt_lookup Hxc_lookup
        $$ [$Hs $Hl] as Hl
      wp_for_post
      iframe
      iexists _, _, tv
      iframe
      ipureintro
      refine ⟨by word, by word, by word,
        HP.step _ _ _ _ (by word) (by word) (by word) (by word) Hxrt_lookup Hxc_lookup,
        by omega, ?_⟩
      rw [er, ec]
      have := sift_swap Hheap (by word) Hch Hxrt' Hxc' (Htvt rfl) (by omega) (by omega)
      exact heapOn_D this (by omega)

end proof

end EtcdGrove
end Perennial

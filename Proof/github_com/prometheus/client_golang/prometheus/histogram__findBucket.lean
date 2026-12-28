/-
Proof of `Spec/github_com/prometheus/client_golang/prometheus/histogram__findBucket.lean`, over the real body (#102, 2026-12-28).
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.histogram__findBucket

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode prometheus.metric

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.prometheus.client_golang.prometheus.Assumptions]

theorem prometheus.histogram.findBucket.wp_proof :
    prometheus.histogram.findBucket.spec (GF := GF) (hG := hG) := by
  intro l v
  wp_start as #Hh
  iunfold histogramOk at Hh
  icases Hh with ⟨%sl, %bs, #Hub, #Hsl, %Hlt, -⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    ipureintro; decide
  have hn : 0 < sint.Z sl.len := by word
  have h0 : (0 : Int) ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := ⟨by decide, by simpa using hn⟩
  obtain ⟨x0, hx0⟩ : ∃ x, bs[(sint.Z (W64 0)).toNat]? = some x :=
    ⟨_, List.getElem?_eq_getElem (by have := h0; word)⟩
  rw [if_pos h0]
  wp_apply wp_load_slice_index sl (sint.Z (W64 0)) bs DFrac.discard x0 h0.1 $$ [$Hsl] as -
  · ipureintro; exact hx0
  try wp_auto
  generalize float64Leb v x0 = b0
  wp_if_destruct
  rotate_left
  · iapply HΦ
    ipureintro; decide
  have h1 : (0 : Int) ≤ sint.Z (sl.len - W64 1) ∧ sint.Z (sl.len - W64 1) < sint.Z sl.len := by
    constructor <;> word
  obtain ⟨x1, hx1⟩ : ∃ x, bs[(sint.Z (sl.len - W64 1)).toNat]? = some x :=
    ⟨_, List.getElem?_eq_getElem (by have := h1; word)⟩
  rw [if_pos h1]
  wp_apply wp_load_slice_index sl (sint.Z (sl.len - W64 1)) bs DFrac.discard x1 h1.1 $$ [$Hsl] as -
  · ipureintro; exact hx1
  try wp_auto
  generalize (float64Leb x1 v && !float64Eq v x1) = b1
  wp_if_destruct
  rotate_left
  · iapply HΦ
    ipureintro; word
  wp_if_destruct
  rotate_left
  · exfalso; word
  -- the linear search
  rename_i ik_ptr
  irename : (ik_ptr ↦ zero_val w64 : IProp GF) => ik
  ihave IH : iprop(∃ (j k b : w64), "i" ∷ i_ptr ↦ j ∗ "ik" ∷ ik_ptr ↦ k ∗ "bound" ∷ bound_ptr ↦ b ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len⌝) $$ [i ik bound]
  · iexists W64 0, _, _
    iframe
    ipureintro
    exact ⟨by decide, Int.le_trans h0.1 (Int.le_of_lt h0.2)⟩
  wp_for IH
  by_cases Hjl : sint.Z j < sint.Z sl.len
  · simp only [decide_eq_true Hjl, ↓reduceIte]
    wp_auto
    try simp only [Hj.1, Hjl, and_self, ↓reduceIte]
    obtain ⟨x, hx⟩ : ∃ x, bs[(sint.Z j).toNat]? = some x := ⟨_, List.getElem?_eq_getElem (by word)⟩
    wp_apply wp_load_slice_index sl (sint.Z j) bs DFrac.discard x Hj.1 $$ [$Hsl] as -
    · ipureintro; exact hx
    try wp_auto
    generalize float64Leb v x = b2
    wp_if_destruct
    · wp_for_post
      iframe HΦ «$res0» h v n
      iexists _, _, _
      iframe
      ipureintro
      constructor <;> word
    · wp_for_post
      iapply HΦ
      ipureintro; exact Hj.1
  · simp only [decide_eq_false Hjl, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    iapply HΦ
    ipureintro; exact Hlen.2

end proof

end EtcdGrove
end Perennial

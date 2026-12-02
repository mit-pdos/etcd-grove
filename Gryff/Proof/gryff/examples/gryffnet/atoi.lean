/- Lean-first (no Rocq counterpart).

`gryffnet.atoi`'s proof (the kit's `KitServer.lean`'s `wp_atoi`, at five digits).
-/
module

public import Gryff.Spec.gryff.examples.gryffnet.atoi

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace gryff.examples.gryffnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : gryff.examples.gryffnet.Assumptions]

set_option goose.wp.extras true

theorem atoi.wp_proof : atoi.spec (GF := GF) (hG := hG) := by
  intro s hd hl
  wp_start as -
  wp_auto
  ihave IH : iprop(∃ j : Nat, "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ W64 (decVal (s.take j)) ∗
      ⌜j ≤ s.length⌝) $$ [i n]
  · iexists 0; iframe; ipureintro; simp
  wp_for IH
  icases IH with %Hj
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
  have hjs : (j : Int) < 2 ^ 63 := by omega
  by_cases hlt : j < s.length
  · have hlt' : sint.Z (W64 (j : Int)) < sint.Z (W64 (s.length : Int)) := by word
    simp only [hlt', decide_true, ↓reduceIte]
    try wp_auto
    have hjn : sint.nat (W64 (j : Int)) = j := by word
    rw [if_pos (by word), hjn, List.getElem?_eq_getElem hlt]
    try wp_auto
    have hc := hd s[j] (List.getElem_mem hlt)
    unfold isDigit at hc
    have hc8 := s[j].isLt
    have h0 : sint.Z (W64 0) ≤ sint.Z (W64 (uint.Z s[j]) - W64 48) := by
      simp only [uint.nat] at hc; word
    have h9 : sint.Z (W64 (uint.Z s[j]) - W64 48) ≤ sint.Z (W64 9) := by
      simp only [uint.nat] at hc; word
    simp only [h0, h9, decide_true, ↓reduceIte]
    try wp_auto
    simp only [h9, decide_true, ↓reduceIte]
    try wp_auto
    wp_for_post
    iframe
    iexists j + 1
    have htk : List.take (j + 1) s = List.take j s ++ [s[j]] := by
      rw [List.take_succ, List.getElem?_eq_getElem hlt]; rfl
    have hdl := decVal_lt (List.take j s) (fun c hc' => hd c (List.mem_of_mem_take hc'))
    have hlj : (List.take j s).length = j := by simp; omega
    rw [hlj] at hdl
    have hp : 10 ^ j ≤ 10 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
    have hv : W64 (↑(decVal (List.take j s))) * W64 10 + (W64 (uint.Z s[j]) - W64 48) =
        W64 (↑(decVal (List.take (j + 1) s))) := by
      rw [htk, decVal_snoc]
      simp only [uint.nat] at hc ⊢
      have : (10 : Nat) ^ 5 = 100000 := by decide
      word
    rw [hv, show W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) by word]
    iframe
    ipureintro; omega
  · have hge : ¬ sint.Z (W64 (j : Int)) < sint.Z (W64 (s.length : Int)) := by word
    have hj : j = s.length := by omega
    subst hj
    have hft : (#false : val) ≠ #true := fun h => Bool.noConfusion (go.intoVal_inj h)
    simp only [hge, decide_false, hft, decide_true, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    rw [List.take_length]
    iapply HΦ; itrivial

end proof

end gryff.examples.gryffnet

end Perennial

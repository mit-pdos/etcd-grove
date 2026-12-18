/-
The proof of `Spec/os/prefixAndSuffix.lean`: the loop finds no `/`, then Perennial's
`bytealg.LastIndexByteString(pattern, '*')` and the two slices. Lean-first.
-/
module

public import Spec.os.prefixAndSuffix
public import Proof.os.PathParent
public import Perennial.Proof.internal.bytealg.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

theorem os.prefixAndSuffix.wp_proof : os.prefixAndSuffix.spec (GF := GF) (hG := hG) := by
  intro pattern hs
  wp_start
  try wp_auto
  irename «prefix» => Hpfx
  irename «suffix» => Hsfx
  ihave HI : (∃ (n : Nat), "i" ∷ i_ptr ↦ W64 (n : Int) ∗ "%Hn" ∷ ⌜n ≤ pattern.length⌝ : IProp GF) $$ [i]
  · iexists 0; iframe; ipureintro; omega
  wp_for HI
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %hlen
  try wp_auto
  by_cases hn : n < pattern.length
  · simp only [show sint.Z (W64 (n : Int)) < sint.Z (W64 pattern.length) by word, _root_.decide_true]
    rw [if_pos (by simp)]
    try wp_auto
    simp only [show (0 : Int) ≤ sint.Z (W64 (n : Int)) by word, ↓reduceIte,
      show sint.nat (W64 (n : Int)) = n by word, List.getElem?_eq_getElem hn]
    try wp_auto
    wp_apply os.wp_IsPathSeparatorF
    have hc : pattern[n] ≠ slashB := fun h => hs (h ▸ List.getElem_mem hn)
    rw [decide_eq_false hc]
    try wp_auto
    wp_for_post
    iframe
    iexists n + 1
    rw [show W64 (n : Int) + W64 1 = W64 ((n + 1 : Nat) : Int) by word]
    iframe
    ipureintro; omega
  · have hn' : n = pattern.length := by omega
    subst hn'
    simp only [show ¬ sint.Z (W64 (pattern.length : Int)) < sint.Z (W64 pattern.length) by word,
      _root_.decide_false]
    rw [if_neg (by simp only [decide_eq_true_eq]; intro h; exact Bool.false_ne_true (go.intoVal_inj h)),
      if_pos (by simp)]
    try wp_auto
    wp_apply internal.bytealg.wp_LastIndexByteString as %hlen2
    try wp_auto
    have hb := internal.bytealg.lastIndexByte_bounds pattern (W8 42)
    unfold os.tmpPfx os.tmpSfx os.tmpStar
    by_cases hp : internal.bytealg.lastIndexByte pattern (W8 42) = -1
    · rw [hp]
      try wp_auto
      repeat' (first | wp_if_destruct | wp_auto)
      all_goals
        isimp only [hp, ↓reduceIte] at HΦ
        rw [show (zero_val GoString) = ([] : GoString) from rfl]
        iapply HΦ
        try itrivial
    · have hp0 : 0 ≤ internal.bytealg.lastIndexByte pattern (W8 42) := by omega
      have hne : W64 (internal.bytealg.lastIndexByte pattern (W8 42)) ≠ W64 (-1) := by
        intro h; apply hp
        have := congrArg sint.Z h
        word
      rw [decide_eq_false hne]
      try wp_auto
      have hL : sint.Z (W64 (internal.bytealg.lastIndexByte pattern (W8 42))) =
          internal.bytealg.lastIndexByte pattern (W8 42) := by word
      rw [if_pos (show 0 ≤ sint.Z (W64 0) ∧
          sint.Z (W64 0) ≤ sint.Z (W64 (internal.bytealg.lastIndexByte pattern (W8 42))) ∧
          sint.Z (W64 (internal.bytealg.lastIndexByte pattern (W8 42))) ≤ ↑(List.length pattern) by
        refine ⟨by word, by word, by word⟩)]
      try wp_auto
      try wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %hlen3
      try wp_auto
      rw [if_pos (show 0 ≤ sint.Z (W64 (internal.bytealg.lastIndexByte pattern (W8 42)) + W64 1) ∧
          sint.Z (W64 (internal.bytealg.lastIndexByte pattern (W8 42)) + W64 1) ≤
            sint.Z (W64 ↑(List.length pattern)) ∧
          sint.Z (W64 ↑(List.length pattern)) ≤ ↑(List.length pattern) by
        refine ⟨by word, by word, by word⟩)]
      rw [show sint.nat (W64 ↑(List.length pattern)) -
            sint.nat (W64 (internal.bytealg.lastIndexByte pattern (W8 42)) + W64 1) =
          pattern.length - ((internal.bytealg.lastIndexByte pattern (W8 42)).toNat + 1) by word,
        show sint.nat (W64 (internal.bytealg.lastIndexByte pattern (W8 42)) + W64 1) =
          (internal.bytealg.lastIndexByte pattern (W8 42)).toNat + 1 by word,
        List.take_of_length_le (l := List.drop ((internal.bytealg.lastIndexByte pattern (W8 42)).toNat + 1) pattern)
          (i := pattern.length - ((internal.bytealg.lastIndexByte pattern (W8 42)).toNat + 1))
          (by simp only [List.length_drop]; exact Nat.le_refl _)]
      try wp_auto
      isimp only [hp, ↓reduceIte] at HΦ
      simp only [show sint.nat (W64 (internal.bytealg.lastIndexByte pattern (W8 42))) - 0 =
          (internal.bytealg.lastIndexByte pattern (W8 42)).toNat by word, List.drop_zero]
      iapply HΦ
      try itrivial

end proof

end EtcdGrove
end Perennial

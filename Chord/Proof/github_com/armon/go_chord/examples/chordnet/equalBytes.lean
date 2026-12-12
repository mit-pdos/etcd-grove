/- Lean-first (no Rocq counterpart).

The proof of `chordnet.equalBytes.spec`: the lengths, then the bytes in order.
-/
module

public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.equalBytes


@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.armon.go_chord.examples.chordnet

open github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.examples.chordnet.Assumptions]
variable [π : Net.NetProtoGS]

set_option goose.wp.extras true

theorem equalBytes.wp_proof :
    equalBytes.spec (GF := GF) (hG := hG) := by
  intro a b xs ys dqa dqb
  wp_start as ⟨Ha, Hb⟩
  ihave %Hla := ownSlice_len _ _ _ $$ Ha
  ihave %Hlb := ownSlice_len _ _ _ $$ Hb
  wp_auto
  wp_if_destruct
  rotate_left
  · have hne : xs ≠ ys := by
      intro h; subst h; word
    rw [decide_eq_false hne]
    iapply HΦ
    iframe
  ihave HI : (∃ (k : Nat), "i" ∷ i_ptr ↦ W64 k ∗
      "%Hk" ∷ ⌜k ≤ xs.length ∧ xs.take k = ys.take k⌝ : IProp GF) $$ [i]
  · iexists 0
    iframe
    ipureintro
    simp
  wp_for HI
  obtain ⟨Hk1, Hpre⟩ := Hk
  wp_if_destruct
  · have hk : k < xs.length := by word
    have hky : k < ys.length := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    have hcb : sint.Z (W64 (k : Int)) < sint.Z b.len := by word
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨x, hx⟩ : ∃ x, xs[k]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
    obtain ⟨y, hy⟩ : ∃ y, ys[k]? = some y := ⟨_, List.getElem?_eq_getElem hky⟩
    try wp_auto
    simp only [h0, Hif, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index a (sint.Z (W64 (k : Int))) xs dqa x h0) $$ [Ha] as Ha
    · iframe; ipureintro; rw [hsk]; exact hx
    simp only [h0, hcb, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index b (sint.Z (W64 (k : Int))) ys dqb y h0) $$ [Hb] as Hb
    · iframe; ipureintro; rw [hsk]; exact hy
    wp_if_destruct
    · subst Hif
      wp_for_post
      iframe
      iexists (k + 1)
      have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
        rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
      rw [hwk]
      iframe
      ipureintro
      refine ⟨by omega, ?_⟩
      rw [List.take_add_one, List.take_add_one, hx, hy, Hpre]
    · have hne : xs ≠ ys := by
        intro h; subst h; rw [hx] at hy; exact Hif (Option.some.inj hy)
      wp_for_post
      rw [decide_eq_false hne]
      iapply HΦ
      iframe
  · have hkl : k = xs.length := by word
    have hyl : ys.length = xs.length := by word
    have heq : xs = ys := by
      rw [← List.take_length (l := xs), ← List.take_length (l := ys), hyl, ← hkl]
      exact Hpre
    rw [decide_eq_true heq]
    iapply HΦ
    iframe

end proof

end github_com.armon.go_chord.examples.chordnet

end Perennial

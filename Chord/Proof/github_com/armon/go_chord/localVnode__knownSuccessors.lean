/- Lean-first (no Rocq counterpart).

The proof of `localVnode.knownSuccessors.spec`: the loop's invariant `successors = knownUpTo succs i`.
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__knownSuccessors

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem localVnode.knownSuccessors.wp_proof : localVnode.knownSuccessors.spec (GF := GF) (hG := hG) := by
  intro lv succS succs dq dq'
  wp_start as ⟨Hf, Hsl⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  wp_auto
  ihave HI : (∃ (k s : w64), "i" ∷ i_ptr ↦ k ∗ "successors" ∷ successors_ptr ↦ s ∗
      "Hf" ∷ lv.[localVnode, go!"successors"] ↦{dq} succS ∗ "Hsl" ∷ succS ↦*{dq'} succs ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z succS.len ∧
        s = W64 (knownUpTo succs (sint.nat k) : Int)⌝ : IProp GF) $$ [i successors Hf Hsl]
  · iexists _, _
    iframe i successors Hf Hsl
    ipureintro
    refine ⟨by word, by word, ?_⟩
    have : sint.nat (W64 0) = 0 := by word
    rw [this]; rfl
  wp_for HI
  wp_if_destruct
  · have hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z succS.len := ⟨Hk.1, by assumption⟩
    simp only [hb, _root_.and_self, ↓reduceIte]
    list_elem succs (sint.nat k) as p
    wp_apply wp_load_slice_index succS (sint.Z k) succs _ p hb.1 $$ [Hsl] as Hsl
    · iframe Hsl; ipureintro; exact Hp_lookup
    have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
    wp_if_destruct
    · -- a nil entry: the count stays
      (try wp_auto)
      wp_for_post
      iframe
      iexists _, _
      iframe i successors Hf Hsl
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [hk1]
      have : knownUpTo succs (sint.nat k + 1) = knownUpTo succs (sint.nat k) := by
        simp [knownUpTo, Hp_lookup]
      rw [this]; exact Hk.2.2
    · -- a non-nil entry: the count is `k + 1`
      (try wp_auto)
      wp_for_post
      iframe
      iexists _, _
      iframe i successors Hf Hsl
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [hk1]
      have : knownUpTo succs (sint.nat k + 1) = sint.nat k + 1 := by
        simp only [knownUpTo, Hp_lookup]
        split
        · rename_i h; simp at h; exact absurd h (by simpa using Hif)
        · rfl
      rw [this]; word
  · (try wp_auto)
    have hkl : sint.nat k = succs.length := by
      have := Hlen.1; have := Hk.2.1
      word
    obtain ⟨-, -, rfl⟩ := Hk
    unfold knownOf
    rw [← hkl]
    iapply HΦ
    iframe Hf Hsl

end proof

end github_com.armon.go_chord

end Perennial

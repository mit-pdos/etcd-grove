/- Lean-first (no Rocq counterpart).

The proof of `maskBits.spec`: a loop over the bytes, each cleared or masked in place.
-/
module

public import Chord.Spec.github_com.armon.go_chord.maskBits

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

theorem maskBits.wp_proof : maskBits.spec (GF := GF) (hG := hG) := by
  intro b bs bits
  wp_start as Hb
  ihave %Hbl := ownSlice_len $$ Hb
  (try wp_auto)
  ihave HJ : (∃ (k : w64) (cs : List w8), "k" ∷ k_ptr ↦ k ∗ "Hb" ∷ b ↦* cs ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ cs.length = bs.length⌝ : IProp GF) $$ [k Hb]
  · iexists _, bs; iframe k Hb; ipureintro; constructor <;> word
  wp_for HJ
  wp_if_destruct
  · have hk : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z b.len := ⟨Hk.1, by word⟩
    (try wp_auto)
    wp_if_destruct
    · (try wp_auto)
      simp only [hk, _root_.and_self, ↓reduceIte]
      wp_apply wp_store_slice_index b (sint.Z k) cs (W8 0) $$ [Hb] as Hb
      · iframe Hb; ipureintro; rw [Hk.2]; word
      (try wp_auto)
      wp_for_post
      (try wp_auto)
      iframe
      iexists _, _; iframe k Hb; ipureintro; simp only [List.length_set]; exact ⟨by have := hk; word, Hk.2⟩
    · (try wp_auto)
      wp_if_destruct
      · list_elem cs (sint.nat k) as x
        simp only [hk, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index b (sint.Z k) cs _ x (by word) $$ [Hb] as Hb
        · iframe Hb; ipureintro; exact Hx_lookup
        (try wp_auto)
        simp only [hk, _root_.and_self, ↓reduceIte]
        wp_apply wp_store_slice_index b (sint.Z k) cs _ $$ [Hb] as Hb
        · iframe Hb; ipureintro; rw [Hk.2]; word
        (try wp_auto)
        wp_for_post
        (try wp_auto)
        iframe
        iexists _, _; iframe k Hb; ipureintro; simp only [List.length_set]; exact ⟨by have := hk; word, Hk.2⟩
      · (try wp_auto)
        wp_for_post
        (try wp_auto)
        iframe
        iexists _, _; iframe k Hb; ipureintro; constructor <;> word
  · (try wp_auto)
    iapply HΦ
    iexists cs; iframe Hb; ipureintro; exact Hk.2

end proof

end github_com.armon.go_chord

end Perennial

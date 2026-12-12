/- Lean-first (no Rocq counterpart).

The proof of `trimLeadingZeros.spec`: a loop over the leading zeros, then a subslice.
-/
module

public import Chord.Spec.github_com.armon.go_chord.trimLeadingZeros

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

theorem trimLeadingZeros.wp_proof : trimLeadingZeros.spec (GF := GF) (hG := hG) := by
  intro b bs
  wp_start as Hb
  ihave %Hbl := ownSlice_len $$ Hb
  ihave %Hbw := ownSlice_wf $$ Hb
  (try wp_auto)
  ihave HJ : (∃ k : w64, "k" ∷ k_ptr ↦ k ∗ "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z b.len⌝ : IProp GF)
    $$ [k]
  · iexists _; iframe k; ipureintro; word
  wp_for HJ
  wp_if_destruct
  · -- k < len b: test b[k]
    list_elem bs (sint.nat k) as x
    have hk : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z b.len := ⟨Hk.1, by word⟩
    simp only [hk, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index b (sint.Z k) bs _ x (by word) $$ [Hb] as Hb
    · iframe Hb; ipureintro; exact Hx_lookup
    wp_if_destruct
    · (try wp_auto)
      wp_for_post
      (try wp_auto)
      iframe
      iexists _; iframe k; ipureintro; word
    · (try wp_auto)
      simp only [decide_eq_true_eq]
      rw [if_neg (by intro h; apply Hif; simp [h])]
      (try wp_auto)
      simp only [show 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z b.len ∧ sint.Z b.len ≤ sint.Z b.cap from
        ⟨by word, by word, Hbw.2⟩, ↓reduceIte]
      icases (ownSlice_slice (V := w8) k b.len b (DFrac.own 1) bs ⟨by word, by word, by word⟩).1
        $$ Hb with ⟨-, Hs, -⟩
      (try wp_auto)
      iapply HΦ
      iexists _; iexact Hs
  · (try wp_auto)
    simp only [show 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z b.len ∧ sint.Z b.len ≤ sint.Z b.cap from
      ⟨by word, by word, Hbw.2⟩, ↓reduceIte]
    icases (ownSlice_slice (V := w8) k b.len b (DFrac.own 1) bs ⟨by word, by word, by word⟩).1
      $$ Hb with ⟨-, Hs, -⟩
    (try wp_auto)
    iapply HΦ
    iexists _; iexact Hs

end proof

end github_com.armon.go_chord

end Perennial

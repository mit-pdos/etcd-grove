/- Lean-first (no Rocq counterpart).

The proof of `distanceWidth.spec`: by cases on the lengths.
-/
module

public import Chord.Spec.github_com.armon.go_chord.distanceWidth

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

theorem distanceWidth.wp_proof : distanceWidth.spec (GF := GF) (hG := hG) := by
  intro a b bits
  wp_start as %Hl
  (try wp_auto)
  have hw0 : 0 ≤ sint.Z (bits / W64 8 + W64 1) ∨ True := Or.inr trivial
  wp_if_destruct
  · (try wp_auto)
    wp_if_destruct
    · (try wp_auto)
      iapply HΦ
      ipureintro; constructor <;> word
    · (try wp_auto)
      iapply HΦ
      ipureintro; constructor <;> word
  · (try wp_auto)
    wp_if_destruct
    · (try wp_auto)
      iapply HΦ
      ipureintro; constructor <;> word
    · (try wp_auto)
      iapply HΦ
      ipureintro; constructor <;> word

end proof

end github_com.armon.go_chord

end Perennial

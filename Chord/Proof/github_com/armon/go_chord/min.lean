/- Lean-first (no Rocq counterpart).

The proof of `min.spec`.
-/
module

public import Chord.Spec.github_com.armon.go_chord.min

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem min.wp_proof : min.spec (GF := GF) (hG := hG) := by
  intro a b
  wp_start
  wp_auto
  by_cases h : sint.Z a ≤ sint.Z b
  · simp only [h, _root_.decide_true, ↓reduceIte]
    wp_auto
    iapply HΦ; itrivial
  · simp only [h, _root_.decide_false, ↓reduceIte]
    wp_auto
    iapply HΦ; itrivial

end proof

end github_com.armon.go_chord

end Perennial

/- Lean-first (no Rocq counterpart).

The proof of `putBool.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.putBool
public import Chord.Spec.github_com.armon.go_chord.putInt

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

theorem putBool.wp_proof (wp_putInt : putInt.spec (GF := GF) (hG := hG)) :
    putBool.spec (GF := GF) (hG := hG) := by
  intro b bs x hb
  wp_start as ⟨Hb, Hc⟩
  wp_auto
  cases x
  · wp_auto
    wp_apply wp_putInt b bs (W64 0) hb $$ [Hb Hc] as %b' ⟨Hb, Hc⟩
    · iframe Hb Hc
    iapply HΦ; simp only [Bool.false_eq_true, ↓reduceIte]; iframe Hb Hc
  · wp_auto
    wp_apply wp_putInt b bs (W64 1) hb $$ [Hb Hc] as %b' ⟨Hb, Hc⟩
    · iframe Hb Hc
    iapply HΦ; simp only [Bool.false_eq_true, ↓reduceIte]; iframe Hb Hc

end proof

end github_com.armon.go_chord

end Perennial

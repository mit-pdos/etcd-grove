/- Lean-first (no Rocq counterpart).

The proof of `randStabilize.spec`. The fork computes the duration with `math/rand.Int63n` (upstream:
`rand.Float64`, which Goose does not translate; notes/chord-plain-plan.md), guarded so that its
argument is positive.
-/
module

public import Chord.Spec.github_com.armon.go_chord.randStabilize
public import Perennial.Spec.math.rand.Int63n

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem randStabilize.wp_proof
    (wp_Int63n : math.rand.Int63n.spec (GF := GF) (hG := hG)) :
    randStabilize.spec (GF := GF) (hG := hG) := by
  intro cfg cv
  wp_start as #Hcfg
  iStructNamed Hcfg
  wp_auto
  by_cases h : sint.Z (cv.StabilizeMax' - cv.StabilizeMin') ≤ sint.Z (W64 0)
  · simp only [h, _root_.decide_true]
    wp_auto
    iapply HΦ; itrivial
  · simp only [h, _root_.decide_false]
    wp_auto
    ihave #Hrand : isPkgInit (PROP := IProp GF) pkg_id.math.rand $$ []
    · iPkgInit
    have hd : 0 < sint.Z (cv.StabilizeMax' - cv.StabilizeMin') := by
      have : sint.Z (W64 0) = 0 := by decide
      omega
    wp_apply wp_Int63n $$ [] as %x %Hx
    · ipureintro; exact hd
    iapply HΦ; itrivial

end proof

end github_com.armon.go_chord

end Perennial

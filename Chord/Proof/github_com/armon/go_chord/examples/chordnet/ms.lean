/- Lean-first (no Rocq counterpart).

The proof of `chordnet.ms.spec`: `rand.Intn(max + 1)`.
-/
module

public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.ms
public import Perennial.Spec.math.rand.Intn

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

theorem ms.wp_proof
    (wp_Intn : math.rand.Intn.spec (GF := GF) (hG := hG)) :
    ms.spec (GF := GF) (hG := hG) := by
  intro mx hmx
  wp_start
  wp_auto
  wp_apply wp_Intn as %x %Hx
  · ipureintro; word
  iapply HΦ
  itrivial

end proof

end github_com.armon.go_chord.examples.chordnet

end Perennial

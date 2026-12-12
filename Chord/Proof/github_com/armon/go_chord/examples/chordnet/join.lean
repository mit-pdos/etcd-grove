/- Lean-first (no Rocq counterpart).

The proof of `chordnet.join.spec`: `Create`, or `Join` through a random other node until one succeeds
(its address speaks the wire: `chordNet` at that node's vnode 0).
-/
module

public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.join
public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.Config
public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.ms
public import Chord.Spec.github_com.armon.go_chord.Create
public import Chord.Spec.github_com.armon.go_chord.Join
public import Perennial.Spec.math.rand.Intn
public import Perennial.Spec.time.Sleep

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

theorem join.wp_proof
    (wp_Config : Config.spec (GF := GF) (hG := hG))
    (wp_ms : ms.spec (GF := GF) (hG := hG))
    (wp_Create : Create.spec (GF := GF) (hG := hG))
    (wp_Join : Join.spec (GF := GF) (hG := hG))
    (wp_Intn : math.rand.Intn.spec (GF := GF) (hG := hG))
    (wp_Sleep : time.Sleep.spec (GF := GF) (hG := hG)) :
    join.spec (GF := GF) (hG := hG) := by
  sorry

end proof

end github_com.armon.go_chord.examples.chordnet

end Perennial

/- Lean-first (no Rocq counterpart).

The proof of `chordnet.Node.spec` (`Chord/Spec/github_com/armon/go_chord/examples/chordnet/Node.lean`),
over go-chord's cross-package specs (its callees): not written yet (phase 3,
`notes/chord-plain-plan.md` §6).
-/
module

public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.Node
public import Chord.Spec.github_com.armon.go_chord.DefaultConfig
public import Chord.Spec.github_com.armon.go_chord.InitTCPTransport
public import Chord.Spec.github_com.armon.go_chord.Create
public import Chord.Spec.github_com.armon.go_chord.Join
public import Chord.Spec.github_com.armon.go_chord.Ring__Lookup
public import Chord.Spec.github_com.armon.go_chord.Ring__Leave

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace github_com.armon.go_chord.examples.chordnet

open github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.examples.chordnet.Assumptions]
variable [π : Net.NetProtoGS]

theorem Node.wp_proof
    (wp_DefaultConfig : DefaultConfig.spec (GF := GF) (hG := hG))
    (wp_InitTCPTransport : InitTCPTransport.spec (GF := GF) (hG := hG))
    (wp_Create : Create.spec (GF := GF) (hG := hG))
    (wp_Join : Join.spec (GF := GF) (hG := hG))
    (wp_Lookup : Ring.Lookup.spec (GF := GF) (hG := hG))
    (wp_Leave : Ring.Leave.spec (GF := GF) (hG := hG)) :
    Node.spec (GF := GF) (hG := hG) := by
  sorry

end proof

end github_com.armon.go_chord.examples.chordnet

end Perennial

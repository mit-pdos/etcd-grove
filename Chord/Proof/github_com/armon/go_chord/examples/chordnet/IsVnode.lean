/- Lean-first (no Rocq counterpart).

The proof of `chordnet.IsVnode.spec`: the first node address equal to the host (the deployment's
addresses are distinct or not, the first equal one is the host itself), then its eight ids.
-/
module

public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.IsVnode
public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.VnodeId
public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.equalBytes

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

theorem IsVnode.wp_proof
    (wp_VnodeId : VnodeId.spec (GF := GF) (hG := hG))
    (wp_equalBytes : equalBytes.spec (GF := GF) (hG := hG)) :
    IsVnode.spec (GF := GF) (hG := hG) := by
  sorry

end proof

end github_com.armon.go_chord.examples.chordnet

end Perennial

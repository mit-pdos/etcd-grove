/- Lean-first (no Rocq counterpart).

The proof of `chordnet.WellFormed.spec`: craqnet's (the size checks, then the loop over `d.Nodes` with
the map `seen` of the addresses checked so far).
-/
module

public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.WellFormed
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.scw.AddrOk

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

theorem WellFormed.wp_proof
    (wp_AddrOk : github_com.mit_pdos.etcd_grove.examples.lib.scw.AddrOk.spec (GF := GF) (hG := hG)) :
    WellFormed.spec (GF := GF) (hG := hG) := by
  sorry

end proof

end github_com.armon.go_chord.examples.chordnet

end Perennial

/- Lean-first (no Rocq counterpart).

The proof of `TCPTransport.listen.spec`: not written yet.
-/
module

public import Chord.Spec.github_com.armon.go_chord.TCPTransport__listen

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

theorem TCPTransport.listen.wp_proof : TCPTransport.listen.spec (GF := GF) (hG := hG) := by
  sorry

end proof

end github_com.armon.go_chord

end Perennial

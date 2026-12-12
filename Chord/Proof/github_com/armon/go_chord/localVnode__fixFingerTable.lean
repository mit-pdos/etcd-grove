/- Lean-first (no Rocq counterpart).

The proof of `localVnode.fixFingerTable.spec`: not written yet (over `localVnode.FindSuccessors`,
`powerOffset`, `betweenRightIncl`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__fixFingerTable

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

theorem localVnode.fixFingerTable.wp_proof : localVnode.fixFingerTable.spec (GF := GF) (hG := hG) := by
  sorry

end proof

end github_com.armon.go_chord

end Perennial

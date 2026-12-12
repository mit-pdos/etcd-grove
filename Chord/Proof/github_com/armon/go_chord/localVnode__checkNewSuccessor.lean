/- Lean-first (no Rocq counterpart).

The proof of `localVnode.checkNewSuccessor.spec`: not written yet (over the `LocalTransport`'s
`GetPredecessor` and `Ping`, the vnode's lock invariant: `firstSuccessor`, `dropFirstSuccessor`, the
conditional insert).
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__checkNewSuccessor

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

theorem localVnode.checkNewSuccessor.wp_proof : localVnode.checkNewSuccessor.spec (GF := GF) (hG := hG) := by
  sorry

end proof

end github_com.armon.go_chord

end Perennial

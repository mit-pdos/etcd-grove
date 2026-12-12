/- Lean-first (no Rocq counterpart).

The proof of `localVnode.schedule.spec`: not written yet. It needs `time.AfterFunc`'s spec with the
callback `vn.stabilize`, whose own proof needs this spec back (`stabilize` reschedules itself through
`defer vn.schedule()`): the two are linked together, by Löb induction over the timer's later.
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__schedule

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

theorem localVnode.schedule.wp_proof : localVnode.schedule.spec (GF := GF) (hG := hG) := by
  sorry

end proof

end github_com.armon.go_chord

end Perennial

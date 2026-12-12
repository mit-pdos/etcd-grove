/- Lean-first (no Rocq counterpart).

The proof of `Create.spec` (`Chord/Spec/github_com/armon/go_chord/Create.lean`): not written yet (phase 3,
`notes/chord-plain-plan.md` §6). Its callees' specs become hypotheses of `wp_proof` as it is written.
-/
module

public import Chord.Spec.github_com.armon.go_chord.Create

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : Net.NetProtoGS]

theorem Create.wp_proof : Create.spec (GF := GF) (hG := hG) := by
  sorry

end proof

end github_com.armon.go_chord

end Perennial

/- Lean-first (no Rocq counterpart).

`attempt()` (`attempt.spec`, `Specs.lean`): `time.Duration(AttemptMs) * time.Millisecond`, some
duration (the orchestrator's and a client's wait for one operation's reply).
-/
module

public import Rabia.Proof.rabia.examples.rabianet.Specs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.rabia.examples.rabianet

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : rabia.examples.rabianet.Assumptions]

/-- `attempt()` (`attempt.spec`). -/
theorem attempt.wp_proof : attempt.spec (GF := GF) := by
  wp_start
  wp_auto
  iapply HΦ
  itrivial

end proof

end Perennial.rabia.examples.rabianet

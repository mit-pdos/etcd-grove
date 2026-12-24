/-
Package initialization of `go_uber_org.zap.internal.stacktrace`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact: `_stackPool` holds a fixed pool of stacks (p2-su-zap, 2026-12-24; until then `True`). Its initializer
allocates its variable, initializes its imports and runs its translated initializer (pinC zap, 2026-12-16; until then the
variable was skipped): `_stackPool = pool.New(func() *Stack {...})` (proved).
-/
module

public import Proof.go_uber_org.zap.PkgInit
public import Proof.go_uber_org.zap.buffer.Init
public import Proof.go_uber_org.zap.internal.bufferpool.Init
public import Proof.go_uber_org.zap.internal.pool.Init
public import Proof.runtime.Init

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial

/-- `x ∈ [a, ..., x, ...]`, linear in the list (`simp` overflows on the long ones). -/
local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

end Perennial

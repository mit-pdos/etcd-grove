/-
Package initialization of `go_etcd_io.etcd.pkg.v3.osutil`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact (`osutilInit`, `Base.lean`): the two mutexes with their invariants, over the empty list of
handlers. Its initializer initializes its imports, allocates its variables and stores the function value
`setDflSignal = dflSignal` (not called); the two mutexes and `interruptHandlers` are zero.
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.osutil.Base
public import Perennial.Proof.sync.Link
public import Proof.go_etcd_io.etcd.client.pkg.v3.verify.Init
public import Proof.go_uber_org.zap.Init
public import Proof.os.Init
public import Proof.os.signal.Init
public import Proof.syscall.Init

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

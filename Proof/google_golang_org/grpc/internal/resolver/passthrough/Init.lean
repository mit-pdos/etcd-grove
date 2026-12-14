/-
Package initialization of `google_golang_org.grpc.internal.resolver.passthrough`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact (`passthroughInit`, `cache/v3/Base.lean`; #81 grpc registry, 2026-12-03, until then `True`):
its builder is registered. Its initializer initializes its import (`resolver`) and runs its translated
`init` function (grpc-model, 2026-12-02, #81 G0), `resolver.Register(&passthroughBuilder{})`, whose insert in
`resolver`'s registry goes through `resolver`'s init-time invariant (`wp_reg_insert_pt`), knowing its own
package is not initialized (`wp_package_init_lb_self`: the registry is not frozen yet).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Perennial.Proof.errors.Link
public import Proof.google_golang_org.grpc.resolver.Init
public import Proof.google_golang_org.grpc.internal.Hooks
public import Proof.google_golang_org.grpc.resolver.Registry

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

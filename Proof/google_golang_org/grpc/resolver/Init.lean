/-
Package initialization of `google_golang_org.grpc.resolver`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact (`resolverInit`, `cache/v3/Base.lean`;
grpc-model, 2026-12-02, #81 G0, until then `True`): `m` holds a map for good, whose contents are in an
init-time invariant (`initInv`), for `Register`, which package initializers call (the `init`s of
`internal/resolver/passthrough` and `unix`). Its initializer allocates its two variables and runs their
translated initializers (`m = make(map[string]Builder)`, `defaultScheme = "passthrough"`,
`resolver.go:38-43`), after initializing its imports. (#81 grpc registry, 2026-12-03) The invariant's
resource is `regR` (`regR_alloc`: open, nothing registered), which grpc's initializer freezes.
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Perennial.Proof.context.Link
public import Perennial.Proof.strings.Link
public import Proof.google_golang_org.grpc.attributes.Init
public import Proof.google_golang_org.grpc.credentials.Init
public import Proof.google_golang_org.grpc.experimental.stats.Init
public import Proof.google_golang_org.grpc.serviceconfig.Init
public import Proof.net.Init
public import Proof.net.url.Init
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

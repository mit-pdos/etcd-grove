/-
Package initialization of `google_golang_org.grpc.encoding`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact (`encodingInit`, `cache/v3/Base.lean`; grpc-model, 2026-12-02, #81 G0): `registeredCodecs`
holds a map for good, whose contents are in an init-time invariant (`initInv`), for `RegisterCodecV2`,
which package initializers call (`encoding/proto`'s `init`). Its initializer allocates `registeredCompressor`
and `registeredCodecs`, initializes its imports, runs their translated initializers (empty maps) and its
translated `init` function, which stores a closure in `encoding/internal`'s `RegisterCompressorForTesting`,
through that package's hook cell (`wp_store_hook`).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Perennial.Proof.io.Link
public import Perennial.Proof.slices.Link
public import Perennial.Proof.strings.Link
public import Proof.google_golang_org.grpc.encoding.internal.Init
public import Proof.google_golang_org.grpc.internal.grpcutil.Init
public import Proof.google_golang_org.grpc.mem.Init
public import Proof.google_golang_org.grpc.internal.Hooks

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

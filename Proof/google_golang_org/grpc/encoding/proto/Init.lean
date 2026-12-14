/-
Package initialization of `google_golang_org.grpc.encoding.proto`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact is `True`. Its initializer initializes its import (`encoding`) and runs its translated
`init` function (grpc-model, 2026-12-02, #81 G0), `encoding.RegisterCodecV2(&codecV2{})`, whose insert in
`encoding`'s `registeredCodecs` goes through `encoding`'s init-time invariant (`wp_initMap_insert`); the
key is `strings.ToLower("proto")` (`strings.ToLower`'s spec).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Perennial.Proof.fmt.Link
public import Proof.go_etcd_io.raft.v3.Init
public import Proof.google_golang_org.grpc.encoding.Init
public import Proof.google_golang_org.grpc.mem.Init
public import Proof.google_golang_org.protobuf.protoadapt.Init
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

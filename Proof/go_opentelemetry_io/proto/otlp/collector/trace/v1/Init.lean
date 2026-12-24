/-
Package initialization of `go_opentelemetry_io.proto.otlp.collector.trace.v1`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact is `True`. Its initializer compiles the export route's path (as
etcd's `gw` packages), stores the forwarding function, sets the service descriptor
`TraceService_ServiceDesc` and runs its `init`, whose trusted model does nothing (its `TrustedCode`: the
file descriptor's registration).
-/
module

public import Proof.go_opentelemetry_io.proto.otlp.collector.trace.v1.Base
public import Perennial.Proof.errors.Link
public import Proof.github_com.grpc_ecosystem.grpc_gateway.v2.runtime.Init
public import Proof.github_com.grpc_ecosystem.grpc_gateway.v2.utilities.Init
public import Proof.go_opentelemetry_io.proto.otlp.trace.v1.Init
public import Proof.google_golang_org.grpc.Init
public import Proof.google_golang_org.grpc.codes.Init
public import Proof.google_golang_org.grpc.metadata.Init
public import Proof.google_golang_org.grpc.status.Init
public import Proof.google_golang_org.protobuf.reflect.protoreflect.Init
public import Proof.google_golang_org.protobuf.runtime.protoimpl.Init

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

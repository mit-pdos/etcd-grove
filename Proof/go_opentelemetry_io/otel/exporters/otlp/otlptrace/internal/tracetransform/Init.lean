/-
Package initialization of `go_opentelemetry_io.otel.exporters.otlp.otlptrace.internal.tracetransform`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact is `True`. Its initializer initializes its imports (it has no initialized
variable).
-/
module

public import Proof.go_opentelemetry_io.otel.exporters.otlp.otlptrace.internal.tracetransform.Base
public import Perennial.Proof.math.Link
public import Proof.go_opentelemetry_io.otel.attribute.Init
public import Proof.go_opentelemetry_io.otel.codes.Init
public import Proof.go_opentelemetry_io.otel.sdk.instrumentation.Init
public import Proof.go_opentelemetry_io.otel.sdk.resource.Init
public import Proof.go_opentelemetry_io.otel.sdk.trace.Init
public import Proof.go_opentelemetry_io.otel.trace.Init
public import Proof.go_opentelemetry_io.proto.otlp.common.v1.Init
public import Proof.go_opentelemetry_io.proto.otlp.resource.v1.Init
public import Proof.go_opentelemetry_io.proto.otlp.trace.v1.Init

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

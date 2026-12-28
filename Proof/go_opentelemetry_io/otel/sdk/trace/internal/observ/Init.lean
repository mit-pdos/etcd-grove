/-
Package initialization of `go_opentelemetry_io.otel.sdk.trace.internal.observ`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact is `True`. Its initializer allocates its variables, initializes its imports and runs
their translated initializers: `ErrQueueFull` (an
attribute, `AttrErrorType`) and the meter options `meterOpts` (`metric.WithInstrumentationVersion(sdk.Version())`,
`metric.WithSchemaURL`), all proved.
-/
module

public import Proof.go_opentelemetry_io.otel.sdk.trace.internal.observ.Base
public import Perennial.Proof.context.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.fmt.Link
public import Proof.go_opentelemetry_io.otel.attribute.Init
public import Proof.go_opentelemetry_io.otel.metric.Init
public import Proof.go_opentelemetry_io.otel.sdk.Init
public import Proof.go_opentelemetry_io.otel.sdk.internal.x.Init
public import Proof.go_opentelemetry_io.otel.semconv.v1_43_0.otelconv.Init
public import Proof.go_opentelemetry_io.otel.trace.Init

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

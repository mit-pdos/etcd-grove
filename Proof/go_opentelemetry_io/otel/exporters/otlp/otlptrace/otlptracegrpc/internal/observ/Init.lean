/-
Package initialization of `go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.internal.observ`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact is `True`. Its initializer allocates its variables, initializes its imports and runs
their translated initializers: pointers to four
`sync.Pool`s, whose `New` are function literals, not called.
-/
module

public import Proof.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.internal.observ.Base
public import Perennial.Proof.context.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.time.Link
public import Proof.go_opentelemetry_io.otel.attribute.Init
public import Proof.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.internal.Init
public import Proof.go_opentelemetry_io.otel.exporters.otlp.otlptrace.otlptracegrpc.internal.x.Init
public import Proof.go_opentelemetry_io.otel.metric.Init
public import Proof.go_opentelemetry_io.otel.semconv.v1_43_0.otelconv.Init
public import Proof.google_golang_org.grpc.codes.Init
public import Proof.net.Init
public import Proof.net.netip.Init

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

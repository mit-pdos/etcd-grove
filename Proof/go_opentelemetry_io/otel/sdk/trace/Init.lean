/-
Package initialization of `go_opentelemetry_io.otel.sdk.trace`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact is `True`. Its initializer allocates its variables, initializes its imports and runs
their translated initializers: two `errors.New`
errors and the interface assertions; two counters stay at zero.
-/
module

public import Proof.go_opentelemetry_io.otel.sdk.trace.Base
public import Perennial.Proof.context.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.reflect.Link
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.strings.Link
public import Perennial.Proof.sync.Link
public import Perennial.Proof.sync.atomic.Link
public import Perennial.Proof.time.Link
public import Proof.go_opentelemetry_io.otel.attribute.Init
public import Proof.go_opentelemetry_io.otel.codes.Init
public import Proof.go_opentelemetry_io.otel.sdk.instrumentation.Init
public import Proof.go_opentelemetry_io.otel.sdk.internal.attrnorm.Init
public import Proof.go_opentelemetry_io.otel.sdk.resource.Init
public import Proof.go_opentelemetry_io.otel.sdk.trace.internal.env.Init
public import Proof.go_opentelemetry_io.otel.sdk.trace.internal.observ.Init
public import Proof.go_opentelemetry_io.otel.trace.Init
public import Proof.go_opentelemetry_io.otel.trace.embedded.Init
public import Proof.go_opentelemetry_io.otel.trace.noop.Init
public import Proof.os.Init
public import Proof.runtime.trace.Init
public import Perennial.Proof.errors.NewVar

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

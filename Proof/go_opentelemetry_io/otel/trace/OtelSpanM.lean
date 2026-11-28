/-
**What an otel span's methods do** (pr-nocrash/etcd-22774, 2026-11-27: etcd-io/etcd#22774 bridges
`traceutil.Trace` with OpenTelemetry spans; the provider and its tracers, `OtelSpanOk.lean`).
Lean-first (no Rocq counterpart).

* `trace.otelSpanM sp` (persistent): what otel's spans' methods do: `End`, `AddEvent`,
  `RecordError`, `IsRecording` and `SetAttributes` return (the methods a `traceutil.Trace` calls
  on its span).
* The trust boundary (otel v1.47.0, whose spans are untranslated): `trace.otelSpan_noopSpan` (the
  no-op span is otel's: `trace.otelSpan`, the opaque trusted predicate of `Proof/context/LibKeys.lean`)
  and `trace.otelSpan_methods`.
-/
module

public import Proof.context.LibKeys

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_opentelemetry_io.otel

section methods
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **What an otel span's methods do** (persistent): a non-nil interface value whose `End(opts...)`,
`AddEvent(name, opts...)`, `RecordError(err, opts...)` and `SetAttributes(kv...)` return and whose
`IsRecording()` returns a `bool` (the methods a `traceutil.Trace` calls on its span). -/
def trace.otelSpanM (sp : GoInterface) : IProp GF :=
  iprop(∃ si : GoInterfaceOk, ⌜sp = GoInterface.ok si⌝ ∗
    □ (∀ (opts : GoSlice),
      {{ True }} (App (Val #(methods si.ty go!"End" si.v)) (Val #opts)) {{ RET #(); True }}) ∗
    □ (∀ (name : GoString) (opts : GoSlice),
      {{ True }} (App (App (Val #(methods si.ty go!"AddEvent" si.v)) (Val #name)) (Val #opts))
      {{ RET #(); True }}) ∗
    □ (∀ (err : GoInterface) (opts : GoSlice),
      {{ True }} (App (App (Val #(methods si.ty go!"RecordError" si.v)) (Val #err)) (Val #opts))
      {{ RET #(); True }}) ∗
    □ ({{ True }} (App (Val #(methods si.ty go!"IsRecording" si.v)) (Val #()))
        {{ (b : Bool), RET #b; True }}) ∗
    □ (∀ (kv : GoSlice),
      {{ True }} (App (Val #(methods si.ty go!"SetAttributes" si.v)) (Val #kv)) {{ RET #(); True }}))

instance trace.otelSpanM_persistent (sp : GoInterface) :
    Persistent (trace.otelSpanM (GF := GF) sp) := by
  unfold trace.otelSpanM; infer_instance

end methods

/-! ### The trust boundary (otel v1.47.0) -/

/-- (TRUSTED) **otel's no-op span is otel's** (`trace.otelSpan`): `noopSpanInstance`'s value, a
`noopSpan{}` (`trace/noop.go`), what `trace.SpanFromContext` returns for a context carrying no span.
`trace.otelSpan`'s docstring lists it (the span of otel's no-op tracer): its methods return
(`IsRecording` returns `false`; `End`, `AddEvent`, `SetAttributes`, `RecordError` are empty) and its
`TracerProvider()` is `noopTracerProvider{}`, whose `Tracer` returns `noopTracer{}`, whose `Start`
returns `ContextWithSpan(ctx, s)` with `s` the context's span if it is a `nonRecordingSpan`, else
`noopSpanInstance` (`trace/noop.go`, v1.47.0): another such span. -/
axiom trace.otelSpan_noopSpan [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    (x : trace.noopSpan) : trace.otelSpan (interface.mkOk trace.noopSpan.ty #x)

/-- (TRUSTED) **An otel span's methods return** (`trace.otelSpanM`). The spans of `trace.otelSpan`
(otel v1.47.0: the SDK's `*recordingSpan` and `nonRecordingSpan`, `trace`'s `noopSpan` and
`nonRecordingSpan`): their `End`, `AddEvent`, `RecordError`, `IsRecording` and `SetAttributes`
return (`*recordingSpan`'s under its own mutex, `sdk/trace/span.go`, its span processors' `OnEnd`
otel's Batch or Simple ones over exporters whose `ExportSpans` returns, by `trace.otelSpan`'s
narrowing; the others' are empty or return a constant). -/
axiom trace.otelSpan_methods [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
    (sp : GoInterface) (h : trace.otelSpan sp) : ⊢ trace.otelSpanM (GF := GF) sp

end EtcdGrove
end Perennial

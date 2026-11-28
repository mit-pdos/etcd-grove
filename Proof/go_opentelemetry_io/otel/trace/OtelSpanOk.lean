/-
**What an otel span does** (pr-nocrash/etcd-22774, 2026-11-27: etcd-io/etcd#22774 bridges
`traceutil.Trace` with OpenTelemetry spans). Lean-first (no Rocq counterpart).

Since etcd-io/etcd#22774 a trace holds a `trace.Span` (`Trace.span`): `EnsureTrace` starts it with
`trace.SpanFromContext(ctx).TracerProvider().Tracer(instrumentationScope).Start(ctx, op, opts...)`,
`Get` stores `trace.SpanFromContext(ctx)` in the empty trace it returns, and the trace's methods call
the span's `IsRecording`, `AddEvent`, `SetAttributes`, `RecordError` and `End`. The spans a trace
holds are otel's (`trace.otelSpan`, the opaque trusted predicate of `Proof/context/LibKeys.lean`):
the span a context made by otel carries (`trace.spanValOk`), otel's no-op span when it carries none,
and the span otel's tracers start.

* `trace.otelSpanM sp` (persistent): what otel's spans' methods do: `End`, `AddEvent`,
  `RecordError`, `IsRecording` and `SetAttributes` return.
* `trace.otelSpanTP sp` (persistent): `TracerProvider()` returns a provider whose `Tracer(...)`
  returns a tracer whose `Start` meets `traceutil.Tracer.Start.spec`'s triple with an otel span
  (`trace.otelSpan`) in place of a span (`trace.tracerStartOk`).
* The trust boundary (otel v1.47.0, a third-party library whose spans, providers and tracers are
  untranslated): `trace.otelSpan_noopSpan` (the no-op span is otel's), `trace.otelSpan_methods` and
  `trace.otelSpan_tp` (an otel span does the above).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Tracer__Start
public import Proof.go_opentelemetry_io.otel.trace.OtelSpanM

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_opentelemetry_io.otel


section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- **The tracer `tr` starts otel spans** (persistent): its `Start(ctx, name, opts...)` meets
`traceutil.Tracer.Start.spec`'s triple (the same premise and context facts), the span it returns
one of otel's (`trace.otelSpan`). -/
def trace.tracerStartOk (tr : GoInterfaceOk) : IProp GF :=
  iprop(□ ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (name : GoString)
    (opts : GoSlice),
  {{ (mvcc.txnCtx ctx cd ∨ srvCtxWeak ctx cd) ∗ trace.spanValOk ctx }}
    (App (App (App (Val #(methods tr.ty go!"Start" tr.v)) (Val #(GoInterface.ok ctx))) (Val #name))
      (Val #opts))
  {{ (ctx' : GoInterfaceOk) (sp : GoInterface), RET (PairV #(GoInterface.ok ctx') #sp);
      (∃ vs : GMap GoInterface GoInterface,
        □ (mvcc.txnCtx ctx cd -∗ mvcc.txnCtx ctx' { cd with Values := vs }) ∗
        (context.isContext ctx cd -∗ context.isContext ctx' { cd with Values := vs })) ∗
      □ (srvCtxWeak ctx cd -∗ srvCtxWeak ctx' cd) ∗
      □ (∀ o : Option Loc, traceutil.ctxTraceIs ctx o -∗ traceutil.ctxTraceIs ctx' o) ∗
      □ (∀ md, metadata.ctxInMD ctx md -∗ metadata.ctxInMD ctx' md) ∗
      ⌜trace.otelSpan sp⌝ ∗ □ (trace.spanCtxOk ctx -∗ trace.spanCtxOk ctx') ∗
      □ (context.startTimeOk ctx -∗ context.startTimeOk ctx') ∗
      □ (context.libCtxOk ctx -∗ context.libCtxOk ctx') ∗
      □ (http.netCtxOkC ctx -∗ http.netCtxOkC ctx') ∗
      □ (v3rpc.ctxCauseOk ctx -∗ v3rpc.ctxCauseOk ctx') }})

instance trace.tracerStartOk_persistent (tr : GoInterfaceOk) :
    Persistent (trace.tracerStartOk (GF := GF) tr) := by
  unfold trace.tracerStartOk; infer_instance

/-- **An otel span's provider** (persistent): the span's `TracerProvider()` returns a provider
whose `Tracer(name, opts...)` returns a tracer starting otel spans (`trace.tracerStartOk`). -/
def trace.otelSpanTP (sp : GoInterface) : IProp GF :=
  iprop(∃ si : GoInterfaceOk, ⌜sp = GoInterface.ok si⌝ ∗
    □ ({{ True }} (App (Val #(methods si.ty go!"TracerProvider" si.v)) (Val #()))
        {{ (tp : GoInterfaceOk), RET #(GoInterface.ok tp);
          □ (∀ (name : GoString) (opts : GoSlice),
            {{ True }} (App (App (Val #(methods tp.ty go!"Tracer" tp.v)) (Val #name)) (Val #opts))
            {{ (tr : GoInterfaceOk), RET #(GoInterface.ok tr); trace.tracerStartOk tr }}) }}))

instance trace.otelSpanTP_persistent (sp : GoInterface) :
    Persistent (trace.otelSpanTP (GF := GF) sp) := by
  unfold trace.otelSpanTP; infer_instance

end defs

/-! ### The trust boundary (otel v1.47.0) -/

/-- (TRUSTED) **An otel span's provider is otel's** (`trace.otelSpanTP`). An otel span's
`TracerProvider()` is one of otel's (`trace.otelSpan`'s docstring: the SDK's provider of otel's own
components, or `trace`'s `noopTracerProvider{}`), whose `Tracer(...)` returns otel's tracer (the
SDK's `*tracer`, or `noopTracer{}`), whose `Start` is what `traceutil.Tracer.Start.spec` says of
otel's tracers (the reasons are there: the context returned is `ContextWithSpan(ctx, s)`, a
`*valueCtx` at otel's `currentSpanKey` over `ctx`, with the span `s` it returns, an otel span;
`noopTracer.Start`, `trace/noop.go`, returns `ContextWithSpan(ctx, s)` with `s` the context's span
when it is a `nonRecordingSpan`, else `noopSpanInstance`), here for the SDK's tracer and `trace`'s
`noopTracer` as well as `noop`'s. Like that spec's, the SDK tracer's claims at otel's key hold with
Go's execution tracer off: with it on (`runtime/trace.Start`), the SDK's `Start` also reads
`ctx.Value(runtime/trace.traceContextKey{})` (`runtime/trace.NewTask`, sdk/trace v1.47.0
`span.go:844-856`), a key the premise does not constrain; no program here turns it on (they start
etcd's server with `etcdserver.NewServer`, `examples/lib/etcdstart`, which registers no pprof
handler; etcd's `embed` serves `/debug/pprof/trace` only with `EnablePprof` or debug logging). -/
axiom trace.otelSpan_tp [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
    {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
    [package_sem : context.Assumptions] (sp : GoInterface) (h : trace.otelSpan sp) :
    ⊢ trace.otelSpanTP (GF := GF) sp

end EtcdGrove
end Perennial

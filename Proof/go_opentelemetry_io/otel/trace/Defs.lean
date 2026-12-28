/-
The vocabulary of `go.opentelemetry.io/otel/trace` (names-only): a span (`trace.isSpan`: one otel
makes with tracing off, whose method facts are `trace.isSpanRaw`) and a
context whose span, under otel's key, is one (`trace.spanCtxOk`). A module of its own, light, so
that grpc's run context (`grpcRunCtx`, `Proof/google_golang_org/grpc/InvGrpc.lean`) can state it.
Lean-first (no Rocq counterpart).
-/
module

public import GeneratedProof.go_opentelemetry_io.otel.trace
public import GeneratedProof.go_opentelemetry_io.otel.trace.noop
public import Perennial.Proof.context

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_opentelemetry_io.otel

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`sp` is a span, of any type** (persistent): a non-nil interface value whose `End()` returns
(tracing has no effect here): `End(opts...)` (`options ...SpanEndOption`; `span.End()`, deferred
in `Watch`'s cancel closure and the server's request path, passes the nil slice) and (2026-10-12,
the server's request path) `AddEvent(name, opts...)` and `RecordError(err, opts...)`; and
(2026-12-04, #81, ledger) `IsRecording()` (returning some boolean), `SetAttributes(kv...)` and
`SetStatus(code, description)` (`codes.Code` is a `uint32`), which otelgrpc's `HandleRPC` calls on the
span of the context it is given (`stats_handler.go:327-385`, v0.71.0). Each of otel's spans has them
(`noopSpan`: `trace.isSpanRaw_noopSpan`; `nonRecordingSpan`, the SDK's `*recordingSpan`). The method facts
themselves, of a span of any type: `trace.isSpan` is what the specs say, this its consequence
(`trace.isSpan_raw`). -/
def trace.isSpanRaw (sp : GoInterface) : IProp GF :=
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
      {{ True }} (App (Val #(methods si.ty go!"SetAttributes" si.v)) (Val #kv))
      {{ RET #(); True }}) ∗
    □ (∀ (c : w32) (d : GoString),
      {{ True }} (App (App (Val #(methods si.ty go!"SetStatus" si.v)) (Val #c)) (Val #d))
      {{ RET #(); True }}))

instance trace.isSpanRaw_persistent (sp : GoInterface) : Persistent (trace.isSpanRaw (GF := GF) sp) := by
  unfold trace.isSpanRaw; infer_instance

/-- **`sp` is a span otel makes with tracing off** (2026-12-28; until then a no-op span, or any span whose
methods the caller stated): `noopSpan` (what `trace.SpanFromContext` returns of a context without a span), or a
`noop.Span` with the zero `SpanContext` (`noopSpanInstance`, what the no-op tracer's `Start` returns of a
context whose span has no span context; otel v1.47.0 `trace/noop.go`, `trace/noop/noop.go:54-75`).

An SDK span is none, nor a remote parent's: the specs that take or give a span cover a server with
`EnableDistributedTracing` off (`v3rpc.grpcCfgOk`), which is every program verified here. Without otelgrpc's
stats handler nothing in grpc, go-grpc-middleware or grpc-prometheus stores a span in a request's context
(`examples/premisefix/streamctx`, `TestRunCtxNoSpan`). -/
def trace.isSpan (sp : GoInterface) : Prop :=
  (∃ x : trace.noopSpan, sp = interface.mkOk trace.noopSpan.ty #x) ∨
  (∃ x : trace.noop.Span, sp = interface.mkOk trace.noop.Span.ty #x ∧
    x.sc' = zero_val trace.SpanContext)

/-- **A `noopSpan` as a `Span` is a span.** -/
theorem trace.isSpan_noopSpan (x : trace.noopSpan) :
    trace.isSpan (interface.mkOk trace.noopSpan.ty #x) := Or.inl ⟨x, rfl⟩

/-- **The no-op tracer's `noopSpanInstance` is a span.** -/
theorem trace.isSpan_noopTracerSpan :
    trace.isSpan (interface.mkOk trace.noop.Span.ty #(zero_val trace.noop.Span)) :=
  Or.inr ⟨zero_val trace.noop.Span, rfl, rfl⟩

/-- otel's span key `currentSpanKey` as an `any` (`trace/context.go`: `type traceContextKeyType int`,
`const currentSpanKey traceContextKeyType = iota`, unexported; `ContextWithSpan(parent, span)` is
`context.WithValue(parent, currentSpanKey, span)`, and `SpanFromContext(ctx)` reads
`ctx.Value(currentSpanKey)`). -/
abbrev trace.spanKeyVal : GoInterface :=
  interface.mkOk trace.traceContextKeyType.ty #(W64 0)

/-- **The context `ctx` holds no span, or one otel makes with tracing off** (persistent): its
`Value(currentSpanKey)` is `nil` or a `trace.isSpan`, in Perennial's chain form (`context.ctxValue`: it holds of
the contexts derived from `ctx` too). What `trace.SpanFromContext` needs of a context (it returns the value when
it is a `Span`, else the no-op span); `context.isContext` says nothing of keys other than `&cancelCtxKey`, so a
context of the program's own could answer otel's key with a span whose `End` panics. -/
def trace.spanCtxOk (ctx : GoInterfaceOk) : IProp GF :=
  _root_.Perennial.context.ctxValue ctx trace.spanKeyVal
    (fun v => v = GoInterface.nil ∨ trace.isSpan v)

instance trace.spanCtxOk_persistent (ctx : GoInterfaceOk) :
    Persistent (trace.spanCtxOk (GF := GF) ctx) := by
  unfold trace.spanCtxOk; infer_instance

end defs

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_opentelemetry_io.otel.trace.Assumptions]

open Iris.ProofMode

/-- **A `noopSpan` as a `Span` has the method facts**: its `End`, `AddEvent`, `RecordError`,
`SetAttributes` and `SetStatus` do nothing, its `IsRecording` returns `false` (translated, `noop.go`). -/
theorem trace.isSpanRaw_noopSpan (x : trace.noopSpan) :
    ⊢ trace.isSpanRaw (GF := GF) (interface.mkOk trace.noopSpan.ty #x) := by
  unfold trace.isSpanRaw
  iexists ⟨trace.noopSpan.ty, #x⟩
  isplitr
  · ipureintro; rfl
  isplitr
  · imodintro
    iintro %opts
    wp_start
    iapply HΦ; itrivial
  isplitr
  · imodintro
    iintro %name %opts
    wp_start
    iapply HΦ; itrivial
  isplitr
  · imodintro
    iintro %err %opts
    wp_start
    iapply HΦ; itrivial
  isplitr
  · imodintro
    wp_start
    wp_auto
    iapply HΦ; itrivial
  isplitr
  · imodintro
    iintro %kv
    wp_start
    iapply HΦ; itrivial
  · imodintro
    iintro %c %d
    wp_start
    iapply HΦ; itrivial

end laws

section noopLaws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_opentelemetry_io.otel.trace.noop.Assumptions]

open Iris.ProofMode

/-- **A `noop.Span` as a `Span` has the method facts**: empty bodies, and `IsRecording` returns `false`
(translated, `noop/noop.go`). -/
theorem trace.isSpanRaw_noopTracerSpan (x : trace.noop.Span) :
    ⊢ trace.isSpanRaw (GF := GF) (interface.mkOk trace.noop.Span.ty #x) := by
  unfold trace.isSpanRaw
  iexists ⟨trace.noop.Span.ty, #x⟩
  isplitr
  · ipureintro; rfl
  isplitr
  · imodintro
    iintro %opts
    wp_start
    iapply HΦ; itrivial
  isplitr
  · imodintro
    iintro %name %opts
    wp_start
    iapply HΦ; itrivial
  isplitr
  · imodintro
    iintro %err %opts
    wp_start
    iapply HΦ; itrivial
  isplitr
  · imodintro
    wp_start
    wp_auto
    iapply HΦ; itrivial
  isplitr
  · imodintro
    iintro %kv
    wp_start
    iapply HΦ; itrivial
  · imodintro
    iintro %c %d
    wp_start
    iapply HΦ; itrivial

/-- **A span has the method facts** (both disjuncts: the methods are translated). -/
theorem trace.isSpan_raw (sp : GoInterface) :
    iprop(⌜trace.isSpan sp⌝) ⊢ trace.isSpanRaw (GF := GF) sp := by
  iintro %h
  rcases h with ⟨x, hx⟩ | ⟨x, hx, -⟩
  · subst hx
    iapply trace.isSpanRaw_noopSpan
  · subst hx
    iapply trace.isSpanRaw_noopTracerSpan

end noopLaws

end EtcdGrove
end Perennial

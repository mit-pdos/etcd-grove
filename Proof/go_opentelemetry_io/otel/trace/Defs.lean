/-
The vocabulary of `go.opentelemetry.io/otel/trace` (names-only): a span (`trace.isSpan`: otel's no-op
span, or a caller-supplied span with the method facts `trace.isSpanRaw`; #94 pin428 G2) and a
context whose span, under otel's key, is one (`trace.spanCtxOk`). A module of its own, light, so
that grpc's run context (`grpcRunCtx`, `Proof/google_golang_org/grpc/InvGrpc.lean`) can state it.
Lean-first (no Rocq counterpart).
-/
module

public import GeneratedProof.go_opentelemetry_io.otel.trace
public import Perennial.Proof.context
public import Perennial.Proof.CallerSupplied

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
themselves, of a span of any type: `trace.isSpan` is what the specs say, this its unfolding
(`trace.isSpan_raw`, `trace.isSpan_of_raw`). -/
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

/-- **`sp` is a span** (persistent; #94 pin428 G2, 2026-12-16, the (3a) shape of `ctxChain`, coordinator-E
7790513163; meaning unchanged: `trace.isSpan_raw`, `trace.isSpan_of_raw`): otel's no-op span `noopSpan`
(the package's own, translated, its methods pinned by otel/trace's `Assumptions`; what
`trace.SpanFromContext` returns of a context without a span), or a span of another type whose methods
the caller states (`trace.isSpanRaw`, marked `Perennial.callerSupplied`). Why the second disjunct is the
caller's: a span reaches the specs here through a context (`trace.spanCtxOk`, `trace.spanCtxOkC`, a
stats handler's or a request's context) or a tracer's `Start` (`traceutil.Tracer.Start`, otelgrpc's
`otelTracerOk`), and it is the span of the tracer the program configured: etcd builds otelgrpc's stats
handler only `if s.Cfg.EnableDistributedTracing` (etcd `server/etcdserver/api/v3rpc/grpc.go:67-69`, rev
d3feef9bc) and always with `otelgrpc.WithTracerProvider(traceProvider)`, the SDK provider it builds
(`server/embed/config_tracing.go:88-97`), whose spans (the SDK's `*recordingSpan`, `nonRecordingSpan`)
are not translated. Caveat: with no provider option otelgrpc would start its spans with otel's global
provider (not exercised by etcd); that is otelgrpc's own claim, which `otelgrpc.NewServerHandler.implOk`
states over `trace.isSpanRaw` (`grpcStatsHandlerOkRaw`), not through this disjunct. -/
def trace.isSpan (sp : GoInterface) : IProp GF :=
  iprop((∃ x : trace.noopSpan, ⌜sp = interface.mkOk trace.noopSpan.ty #x⌝) ∨
    callerSupplied (trace.isSpanRaw sp))

instance trace.isSpan_persistent (sp : GoInterface) : Persistent (trace.isSpan (GF := GF) sp) := by
  unfold trace.isSpan callerSupplied; infer_instance

/-- **A `noopSpan` as a `Span` is a span** (the typed disjunct). -/
theorem trace.isSpan_noopSpan (x : trace.noopSpan) :
    ⊢ trace.isSpan (GF := GF) (interface.mkOk trace.noopSpan.ty #x) := by
  unfold trace.isSpan
  ileft
  iexists x
  ipureintro; rfl

/-- **A span's method facts make it a span** (the caller's disjunct). -/
theorem trace.isSpan_of_raw (sp : GoInterface) :
    trace.isSpanRaw (GF := GF) sp ⊢ trace.isSpan sp := by
  iintro #H
  unfold trace.isSpan
  iright
  iapply callerSupplied_intro
  iexact H

/-- otel's span key `currentSpanKey` as an `any` (`trace/context.go`: `type traceContextKeyType int`,
`const currentSpanKey traceContextKeyType = iota`, unexported; `ContextWithSpan(parent, span)` is
`context.WithValue(parent, currentSpanKey, span)`, and `SpanFromContext(ctx)` reads
`ctx.Value(currentSpanKey)`). -/
abbrev trace.spanKeyVal : GoInterface :=
  interface.mkOk trace.traceContextKeyType.ty #(W64 0)

/-- **The context `ctx`'s span is a span** (persistent; 2026-11-06, the fix of
`notes/axiom-review/otel-spanfromcontext-todo.md`): its `Value(currentSpanKey)`, from any
goroutine, returns `nil` or a span (`trace.isSpan`). Through a pure property `R` of the result
(the value returned satisfies `R`, and every value satisfying `R` is `nil` or a span), so that a
context's laws stated for pure properties (`context.WithValue`'s delegation to its parent at
another key) carry it. What `trace.SpanFromContext` needs of a context (it returns the value
when it is a `Span`, else the no-op span); `context.isContext` says nothing of keys other than
`&cancelCtxKey`, so a context of the program's own could answer otel's key with a span whose
`End` panics. -/
def trace.spanCtxOk (ctx : GoInterfaceOk) : IProp GF :=
  iprop(∃ R : GoInterface → Prop,
    □ (∀ v : GoInterface, ⌜R v⌝ -∗ (⌜v = GoInterface.nil⌝ ∨ trace.isSpan v)) ∗
    □ ({{ True }} (App (Val #(methods ctx.ty go!"Value" ctx.v)) (Val #trace.spanKeyVal))
      {{ (v : GoInterface), RET #v; ⌜R v⌝ }}))

instance trace.spanCtxOk_persistent (ctx : GoInterfaceOk) :
    Persistent (trace.spanCtxOk (GF := GF) ctx) := by
  unfold trace.spanCtxOk; infer_instance

/-- `trace.spanCtxOk` over `trace.isSpanRaw` (#94 pin428 G2): the form `grpcRunCtxRaw` (otelgrpc's own
claim about its stats handler's contexts) states. Equivalent (`trace.spanCtxOk_iff_raw`). -/
def trace.spanCtxOkRaw (ctx : GoInterfaceOk) : IProp GF :=
  iprop(∃ R : GoInterface → Prop,
    □ (∀ v : GoInterface, ⌜R v⌝ -∗ (⌜v = GoInterface.nil⌝ ∨ trace.isSpanRaw v)) ∗
    □ ({{ True }} (App (Val #(methods ctx.ty go!"Value" ctx.v)) (Val #trace.spanKeyVal))
      {{ (v : GoInterface), RET #v; ⌜R v⌝ }}))

instance trace.spanCtxOkRaw_persistent (ctx : GoInterfaceOk) :
    Persistent (trace.spanCtxOkRaw (GF := GF) ctx) := by
  unfold trace.spanCtxOkRaw; infer_instance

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

/-- **A span has the method facts** (both disjuncts: the no-op span's are translated). -/
theorem trace.isSpan_raw (sp : GoInterface) :
    trace.isSpan (GF := GF) sp ⊢ trace.isSpanRaw sp := by
  iintro #H
  unfold trace.isSpan
  icases H with (⟨%x, %hx⟩ | #H)
  · subst hx
    iapply trace.isSpanRaw_noopSpan
  · iapply callerSupplied_elim
    iexact H

/-- `trace.spanCtxOk` and `trace.spanCtxOkRaw` are the same fact (`trace.isSpan_raw`, `trace.isSpan_of_raw`). -/
theorem trace.spanCtxOk_raw (ctx : GoInterfaceOk) :
    trace.spanCtxOk (GF := GF) ctx ⊢ trace.spanCtxOkRaw ctx := by
  iintro #H
  unfold trace.spanCtxOk trace.spanCtxOkRaw
  icases H with ⟨%R, #HR, #HV⟩
  iexists R
  isplitl []
  · imodintro
    iintro %v %hv
    icases HR $$ %v %hv with (%hn | #Hs)
    · ileft; ipureintro; exact hn
    · iright; iapply trace.isSpan_raw $$ Hs
  · iexact HV

theorem trace.spanCtxOk_of_raw (ctx : GoInterfaceOk) :
    trace.spanCtxOkRaw (GF := GF) ctx ⊢ trace.spanCtxOk ctx := by
  iintro #H
  unfold trace.spanCtxOk trace.spanCtxOkRaw
  icases H with ⟨%R, #HR, #HV⟩
  iexists R
  isplitl []
  · imodintro
    iintro %v %hv
    icases HR $$ %v %hv with (%hn | #Hs)
    · ileft; ipureintro; exact hn
    · iright; iapply trace.isSpan_of_raw $$ Hs
  · iexact HV

end laws

end EtcdGrove
end Perennial

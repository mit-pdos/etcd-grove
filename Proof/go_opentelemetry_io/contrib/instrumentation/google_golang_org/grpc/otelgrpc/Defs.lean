/-
**otelgrpc's options** (grpc-otelopt, 2026-12-04, #81; `notes/axiom-review/otelgrpc-newserverhandler-options.md`):
`otelSrvOptOk o`, what `otelgrpc.NewServerHandler`'s spec (a trust-boundary axiom, removed 2026-12-28) took of each of its
options, a definition over the options' structure. otelgrpc v0.71.0's `config.go`: an `Option` is an
interface with the unexported method `apply(*config)`; every constructor returns an `optionFunc` (a
`func(*config)` whose `apply` calls it), and `newConfig` runs `o.apply(c)` on each option over a
fresh `*config`. The option machinery is translated with its bodies (`optionFunc.apply`,
`WithPropagators`, `WithTracerProvider`), the configuration struct `config` too.

* `otelSrvOptOk o` (persistent): `o` is an `optionFunc` `f` (not nil: `newConfig` calls `apply` on a
  nil option and panics) whose call on any `*config` returns, leaving the configuration unchanged or
  changing one field to a value the handler runs with (`otelCfgStep`): the propagators to a
  composition of W3C trace context and baggage (`otelPropagatorOk`), or the tracer provider to one whose
  tracers start spans as the handler needs (`otelTracerProviderOk`). Options carrying user code
  (`WithFilter`, `WithMetricAttributesFn`, `WithPublicEndpointFn`, ...) satisfy no clause: the handler
  runs that code (a filter or attribute function that panics, a provider whose `Tracer` returns nil
  panic in Go), so a spec for one of them would add a clause stating what its function must do.
* `otelTracerProviderOk tp`: a definition premise (otel's SDK, `sdk/trace`, is not translated):
  `tp.Tracer(name, opts)` returns a tracer whose `Start(ctx, name, opts)`, at a context the handler hands
  it (`statsCtxOk`), returns a context that adds only OpenTelemetry's keys (as `grpcStatsHandlerOk`'s
  `TagRPC` post). Discharged where the provider is built (etcd's `embed`, `sdktrace.NewTracerProvider`;
  no proof here builds one: every caller's `TracerOptions` is nil).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcStats
public import GeneratedProof.go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc
public import GeneratedProof.go_opentelemetry_io.otel.propagation

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`q` is one of otel's two standard propagators** (pure): a `propagation.TraceContext{}` (W3C trace
context) or a `propagation.Baggage{}` (W3C baggage), as a `TextMapPropagator`. -/
def otelBasePropagator (q : GoInterface) : Prop :=
  (∃ v : go_opentelemetry_io.otel.propagation.TraceContext,
    q = interface.mkOk go_opentelemetry_io.otel.propagation.TraceContext.ty #v) ∨
  (∃ v : go_opentelemetry_io.otel.propagation.Baggage,
    q = interface.mkOk go_opentelemetry_io.otel.propagation.Baggage.ty #v)

/-- **`p` is a propagator the handler extracts with** (persistent): one of the standard two
(`otelBasePropagator`), or their composition, `propagation.NewCompositeTextMapPropagator(ps...)`'s
`compositeTextMapPropagator(ps)` over a read-only slice of them (etcd's `embed`:
`NewCompositeTextMapPropagator(TraceContext{}, Baggage{})`). -/
def otelPropagatorOk (p : GoInterface) : IProp GF :=
  iprop(⌜otelBasePropagator p⌝ ∨
    ∃ (sl : GoSlice) (ps : List GoInterface),
      ⌜p = interface.mkOk go_opentelemetry_io.otel.propagation.compositeTextMapPropagator.ty #sl ∧
        ∀ q ∈ ps, otelBasePropagator q⌝ ∗ sl ↦*□ ps)

instance otelPropagatorOk_persistent (p : GoInterface) :
    Persistent (otelPropagatorOk (GF := GF) p) := by
  unfold otelPropagatorOk; infer_instance

/-- **`t` is a tracer the handler starts its spans with** (persistent): a non-nil interface `ok ti`
whose `Start(ctx, name, opts)` (`opts` any slice of `SpanStartOption`s), from any goroutine, at a
context `ci` grpc's server may hand a stats handler (`isContext ci cd`, `statsCtxOk ci`), returns
`(ci', span)` with `ci'` a context with `ci`'s `Done`, deadline and cancellation, again one the server
may hand on, answering every key outside OpenTelemetry's packages as `ci` does: what otelgrpc's
`TagRPC` needs of `h.tracer.Start(...)` (v0.71.0 `stats_handler.go:145`) for `grpcStatsHandlerOk`'s
`TagRPC` triple. (otel's SDK tracer: `ContextWithSpan(ctx, span)`, a `WithValue` at otel's
`currentSpanKey`, with an SDK or non-recording span.) -/
def otelTracerOk (t : GoInterface) : IProp GF :=
  iprop(∃ ti : GoInterfaceOk, ⌜t = GoInterface.ok ti⌝ ∗
    □ (∀ (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (name : GoString) (opts : GoSlice),
      {{ context.isContext ci cd ∗ statsCtxOk ci }}
        (App (App (App (Val #(methods ti.ty go!"Start" ti.v)) (Val #(GoInterface.ok ci))) (Val #name))
          (Val #opts))
      {{ (ci' : GoInterfaceOk) (sp : GoInterface) (vs : GMap GoInterface GoInterface),
          RET (PairV #(GoInterface.ok ci') #sp);
          context.isContext ci' { cd with Values := vs } ∗ statsCtxOk ci' ∗ statsCtxFrom ci ci' }}))

instance otelTracerOk_persistent (t : GoInterface) : Persistent (otelTracerOk (GF := GF) t) := by
  unfold otelTracerOk; infer_instance

/-- **`tp` is a tracer provider the handler can use** (persistent; a definition premise, discharged
where the provider is built: otel's SDK is not translated): a non-nil interface `ok tpi` whose
`Tracer(name, opts)`, from any goroutine, returns a tracer `otelTracerOk` (`NewServerHandler` calls
`c.TracerProvider.Tracer(ScopeName, trace.WithInstrumentationVersion(Version))`,
`stats_handler.go:57`; a provider returning a nil tracer makes `TagRPC` panic). -/
def otelTracerProviderOk (tp : GoInterface) : IProp GF :=
  iprop(∃ tpi : GoInterfaceOk, ⌜tp = GoInterface.ok tpi⌝ ∗
    □ (∀ (name : GoString) (opts : GoSlice),
      {{ True }}
        (App (App (Val #(methods tpi.ty go!"Tracer" tpi.v)) (Val #name)) (Val #opts))
      {{ (t : GoInterface), RET #t; otelTracerOk t }}))

instance otelTracerProviderOk_persistent (tp : GoInterface) :
    Persistent (otelTracerProviderOk (GF := GF) tp) := by
  unfold otelTracerProviderOk; infer_instance

/-- **What one option does to otelgrpc's configuration** (persistent): nothing, or set the
propagators to a propagator `otelPropagatorOk`, or set the tracer provider to one
`otelTracerProviderOk`; no other field changes (the filter, the attribute and public-endpoint
functions stay as `newConfig` made them: nil). -/
def otelCfgStep (cv cv' : go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.config) :
    IProp GF :=
  iprop(⌜cv' = cv⌝ ∨
    (∃ p : GoInterface, ⌜cv' = { cv with Propagators' := p }⌝ ∗ otelPropagatorOk p) ∨
    (∃ tp : GoInterface, ⌜cv' = { cv with TracerProvider' := tp }⌝ ∗ otelTracerProviderOk tp))

instance otelCfgStep_persistent
    (cv cv' : go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.config) :
    Persistent (otelCfgStep (GF := GF) cv cv') := by
  unfold otelCfgStep; infer_instance

/-- **The option `o` is one `NewServerHandler` runs with** (persistent): an `optionFunc` `f` (so not
nil) whose call `f(c)` on a `*config` `c`, from any goroutine, returns with `c`'s configuration
changed by one `otelCfgStep` (`newConfig` calls `o.apply(c)`, which is `f(c)`, `config.go:70-72,82-84`). -/
def otelSrvOptOk (o : GoInterface) : IProp GF :=
  iprop(∃ f : GoFunc,
    ⌜o = interface.mkOk go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.optionFunc.ty #f⌝ ∗
    □ (∀ (c : Loc) (cv : go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.config),
      {{ c ↦ cv }} (App (Val #f) (Val #c))
      {{ RET #(); ∃ cv' : go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.config,
          c ↦ cv' ∗ otelCfgStep cv cv' }}))

instance otelSrvOptOk_persistent (o : GoInterface) : Persistent (otelSrvOptOk (GF := GF) o) := by
  unfold otelSrvOptOk; infer_instance

/-- **The option `o` sets the tracer provider** (persistent; #94 pin32 G2, 2026-12-17): an `optionFunc` `f` whose
call `f(c)` on a `*config` `c`, from any goroutine, returns with `c`'s `TracerProvider` set to a provider
`otelTracerProviderOk` and nothing else changed: what `otelgrpc.WithTracerProvider(tp)` returns for a non-nil `tp`
(`config.go:159-165`). `NewServerHandler`'s premise asks for one among its options, so that the provider its handler
runs with is one the caller supplied: `newConfig` starts from otel's global provider and applies the options in order
(`config.go:65-84`), and after this one every later option leaves the provider or sets another `otelTracerProviderOk`
one (`otelCfgStep`). etcd's `embed` always passes `WithTracerProvider(traceProvider)` when tracing is on (etcd
d3feef9bc `server/embed/config_tracing.go:98-107`, `server/embed/etcd.go:242-251`). -/
def otelSrvProvOpt (o : GoInterface) : IProp GF :=
  iprop(∃ f : GoFunc,
    ⌜o = interface.mkOk go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.optionFunc.ty #f⌝ ∗
    □ (∀ (c : Loc) (cv : go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.config),
      {{ c ↦ cv }} (App (Val #f) (Val #c))
      {{ RET #(); ∃ tp : GoInterface, c ↦ { cv with TracerProvider' := tp } ∗ otelTracerProviderOk tp }}))

instance otelSrvProvOpt_persistent (o : GoInterface) : Persistent (otelSrvProvOpt (GF := GF) o) := by
  unfold otelSrvProvOpt; infer_instance

end defs

end EtcdGrove
end Perennial

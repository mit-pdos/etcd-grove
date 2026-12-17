/-
**otelgrpc's options** (grpc-otelopt, 2026-12-04, #81; `notes/axiom-review/otelgrpc-newserverhandler-options.md`):
`otelSrvOptOk o`, what `otelgrpc.NewServerHandler`'s spec (a trust-boundary axiom) takes of each of its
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

/-! ### otelgrpc's own claim about its spans, over `trace.isSpanRaw`

(#94 pin428 G2, 2026-12-16.) `trace.isSpan` is otel's no-op span or a span of the tracer the caller
configured (`callerSupplied (trace.isSpanRaw sp)`). The span in the contexts otelgrpc's stats handler
hands back (`TagRPC`'s post, `HandleRPC`'s context) is the one its own tracer started, which without a
`WithTracerProvider` option is otel's global provider's (etcd always passes the option, but
`otelSrvOptOk` allows none): not the caller's. So `otelgrpc.NewServerHandler.implOk` states its post with
the forms below, over `trace.isSpanRaw` (the same facts: `grpcStatsHandlerOk_of_raw`, which
`NewServerHandler.wp_proof` applies). -/

/-- `trace.spanCtxOkC` over `trace.isSpanRaw`. -/
def trace.spanCtxOkCRaw (ctx : GoInterfaceOk) : IProp GF :=
  iprop(∃ R : GoInterface → Prop,
    □ (∀ v : GoInterface, ⌜R v⌝ -∗ (⌜v = GoInterface.nil⌝ ∨ trace.isSpanRaw v)) ∗
    _root_.Perennial.context.ctxValue ctx trace.spanKeyVal R)

instance trace.spanCtxOkCRaw_persistent (ctx : GoInterfaceOk) :
    Persistent (trace.spanCtxOkCRaw (GF := GF) ctx) := by
  unfold trace.spanCtxOkCRaw; infer_instance

/-- `grpcRunCtx` over `trace.spanCtxOkRaw`. -/
def grpcRunCtxRaw (ci : GoInterfaceOk) : IProp GF :=
  iprop((□ ∀ (n : GoString) (x : val) (Φ : val → IProp GF), ⌜etcdPkgPrefix <+: n⌝ →
    ▷ Φ #GoInterface.nil -∗
    WP (App (Val #(methods ci.ty go!"Value" ci.v))
      (Val #(interface.mkOk (go.GoType.Named n []) x : GoInterface))) {{ Φ }}) ∗
    trace.spanCtxOkRaw ci ∗ context.libCtxOk ci ∗ http.netCtxOk ci ∗ v3rpc.ctxCauseOk ci ∗
    ⌜grpcSrvCtxTy ci⌝)

instance grpcRunCtxRaw_persistent (ci : GoInterfaceOk) :
    Persistent (grpcRunCtxRaw (GF := GF) ci) := by
  unfold grpcRunCtxRaw; infer_instance

/-- `statsCtxOk` over `grpcRunCtxRaw` and `trace.spanCtxOkCRaw`. -/
def statsCtxOkRaw (ci : GoInterfaceOk) : IProp GF :=
  iprop(grpcRunCtxRaw ci ∗ context.libCtxOkC ci ∗ trace.spanCtxOkCRaw ci ∗ http.netCtxOkC ci ∗
    □ ∀ k : GoInterface, ⌜statsOtelKey k⌝ →
      _root_.Perennial.context.ctxValue ci k (fun _ => True))

instance statsCtxOkRaw_persistent (ci : GoInterfaceOk) :
    Persistent (statsCtxOkRaw (GF := GF) ci) := by
  unfold statsCtxOkRaw; infer_instance

/-- `grpcStatsHandlerOk` over `statsCtxOkRaw`: what `otelgrpc.NewServerHandler.implOk` claims of
the handler it returns. -/
def grpcStatsHandlerOkRaw (h : GoInterface) : IProp GF :=
  iprop(∃ hi : GoInterfaceOk, ⌜h = GoInterface.ok hi⌝ ∗ □ (
    (∀ (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (info : Loc),
      {{ context.isContext ci cd ∗ statsCtxOkRaw ci ∗ connTagInfoIs info }}
        (App (App (Val #(methods hi.ty go!"TagConn" hi.v)) (Val #(GoInterface.ok ci))) (Val #info))
      {{ (ci' : GoInterfaceOk) (vs : GMap GoInterface GoInterface), RET #(GoInterface.ok ci');
          context.isContext ci' { cd with Values := vs } ∗ statsCtxOkRaw ci' ∗ statsCtxFrom ci ci' }}) ∗
    (∀ (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (info : Loc),
      {{ context.isContext ci cd ∗ statsCtxOkRaw ci ∗ rpcTagInfoIs info }}
        (App (App (Val #(methods hi.ty go!"TagRPC" hi.v)) (Val #(GoInterface.ok ci))) (Val #info))
      {{ (ci' : GoInterfaceOk) (vs : GMap GoInterface GoInterface), RET #(GoInterface.ok ci');
          context.isContext ci' { cd with Values := vs } ∗ statsCtxOkRaw ci' ∗ statsCtxFrom ci ci' }}) ∗
    (∀ (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (ev : GoInterface),
      {{ context.isContext ci cd ∗ statsCtxOkRaw ci ∗ connEvIs ev }}
        (App (App (Val #(methods hi.ty go!"HandleConn" hi.v)) (Val #(GoInterface.ok ci))) (Val #ev))
      {{ RET #(); True }}) ∗
    (∀ (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (ev : GoInterface),
      {{ context.isContext ci cd ∗ statsCtxOkRaw ci ∗ rpcEvIs ev }}
        (App (App (Val #(methods hi.ty go!"HandleRPC" hi.v)) (Val #(GoInterface.ok ci))) (Val #ev))
      {{ RET #(); True }})))

instance grpcStatsHandlerOkRaw_persistent (h : GoInterface) :
    Persistent (grpcStatsHandlerOkRaw (GF := GF) h) := by
  unfold grpcStatsHandlerOkRaw; infer_instance

end defs

section rawlaws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_opentelemetry_io.otel.trace.Assumptions]

open Iris.ProofMode

theorem trace.spanCtxOkC_raw (ctx : GoInterfaceOk) :
    trace.spanCtxOkC (GF := GF) ctx ⊢ trace.spanCtxOkCRaw ctx := by
  iintro #H
  unfold trace.spanCtxOkC trace.spanCtxOkCRaw
  icases H with ⟨%R, #HR, #HV⟩
  iexists R
  isplitl []
  · imodintro
    iintro %v %hv
    icases HR $$ %v %hv with (%hn | #Hs)
    · ileft; ipureintro; exact hn
    · iright; iapply trace.isSpan_raw $$ Hs
  · iexact HV

theorem trace.spanCtxOkC_of_raw (ctx : GoInterfaceOk) :
    trace.spanCtxOkCRaw (GF := GF) ctx ⊢ trace.spanCtxOkC ctx := by
  iintro #H
  unfold trace.spanCtxOkC trace.spanCtxOkCRaw
  icases H with ⟨%R, #HR, #HV⟩
  iexists R
  isplitl []
  · imodintro
    iintro %v %hv
    icases HR $$ %v %hv with (%hn | #Hs)
    · ileft; ipureintro; exact hn
    · iright; iapply trace.isSpan_of_raw $$ Hs
  · iexact HV

theorem grpcRunCtx_raw (ci : GoInterfaceOk) :
    grpcRunCtx (GF := GF) ci ⊢ grpcRunCtxRaw ci := by
  iintro #H
  iunfold grpcRunCtx at H
  icases H with ⟨#Hv, #Hs, #Hl, #Hn, #Hc, %Ht⟩
  iunfold grpcRunCtxRaw
  isplitl []; · iexact Hv
  isplitl []; · iapply trace.spanCtxOk_raw $$ Hs
  isplitl []; · iexact Hl
  isplitl []; · iexact Hn
  isplitl []; · iexact Hc
  ipureintro; exact Ht

theorem grpcRunCtx_of_raw (ci : GoInterfaceOk) :
    grpcRunCtxRaw (GF := GF) ci ⊢ grpcRunCtx ci := by
  iintro #H
  iunfold grpcRunCtxRaw at H
  icases H with ⟨#Hv, #Hs, #Hl, #Hn, #Hc, %Ht⟩
  iunfold grpcRunCtx
  isplitl []; · iexact Hv
  isplitl []; · iapply trace.spanCtxOk_of_raw $$ Hs
  isplitl []; · iexact Hl
  isplitl []; · iexact Hn
  isplitl []; · iexact Hc
  ipureintro; exact Ht

theorem statsCtxOk_raw (ci : GoInterfaceOk) :
    statsCtxOk (GF := GF) ci ⊢ statsCtxOkRaw ci := by
  iintro #H
  iunfold statsCtxOk at H
  icases H with ⟨#Hr, #Hl, #Hs, #Hn, #Hk⟩
  iunfold statsCtxOkRaw
  isplitl []; · iapply grpcRunCtx_raw $$ Hr
  isplitl []; · iexact Hl
  isplitl []; · iapply trace.spanCtxOkC_raw $$ Hs
  isplitl []; · iexact Hn
  iexact Hk

theorem statsCtxOk_of_raw (ci : GoInterfaceOk) :
    statsCtxOkRaw (GF := GF) ci ⊢ statsCtxOk ci := by
  iintro #H
  iunfold statsCtxOkRaw at H
  icases H with ⟨#Hr, #Hl, #Hs, #Hn, #Hk⟩
  iunfold statsCtxOk
  isplitl []; · iapply grpcRunCtx_of_raw $$ Hr
  isplitl []; · iexact Hl
  isplitl []; · iapply trace.spanCtxOkC_of_raw $$ Hs
  isplitl []; · iexact Hn
  iexact Hk

/-- **otelgrpc's claim gives the shared `grpcStatsHandlerOk`** (the same facts, `statsCtxOk_raw`,
`statsCtxOk_of_raw`). -/
theorem grpcStatsHandlerOk_of_raw (h : GoInterface) :
    grpcStatsHandlerOkRaw (GF := GF) h ⊢ grpcStatsHandlerOk h := by
  iintro #H
  iunfold grpcStatsHandlerOkRaw at H
  icases H with ⟨%hi, %hh, #HTC, #HTR, #HHC, #HHR⟩
  iunfold grpcStatsHandlerOk
  iexists hi
  isplitr
  · ipureintro; exact hh
  imodintro
  isplitr
  · iintro %ci %cd %info !> %Φ ⟨Hc, #Hs, Hi⟩ HΦ
    ihave Hpre : iprop(context.isContext ci cd ∗ statsCtxOkRaw ci ∗ connTagInfoIs info) $$ [Hc Hi]
    · isplitl [Hc]; · iexact Hc
      isplitl []; · iapply statsCtxOk_raw $$ Hs
      iexact Hi
    iapply HTC $$ %ci %cd %info %Φ Hpre
    inext
    iintro %ci' %vs ⟨Hc', #Hs', Hf⟩
    iapply HΦ
    isplitl [Hc']; · iexact Hc'
    isplitl []; · iapply statsCtxOk_of_raw $$ Hs'
    iexact Hf
  isplitr
  · iintro %ci %cd %info !> %Φ ⟨Hc, #Hs, Hi⟩ HΦ
    ihave Hpre : iprop(context.isContext ci cd ∗ statsCtxOkRaw ci ∗ rpcTagInfoIs info) $$ [Hc Hi]
    · isplitl [Hc]; · iexact Hc
      isplitl []; · iapply statsCtxOk_raw $$ Hs
      iexact Hi
    iapply HTR $$ %ci %cd %info %Φ Hpre
    inext
    iintro %ci' %vs ⟨Hc', #Hs', Hf⟩
    iapply HΦ
    isplitl [Hc']; · iexact Hc'
    isplitl []; · iapply statsCtxOk_of_raw $$ Hs'
    iexact Hf
  isplitr
  · iintro %ci %cd %ev !> %Φ ⟨Hc, #Hs, He⟩ HΦ
    ihave Hpre : iprop(context.isContext ci cd ∗ statsCtxOkRaw ci ∗ connEvIs ev) $$ [Hc He]
    · isplitl [Hc]; · iexact Hc
      isplitl []; · iapply statsCtxOk_raw $$ Hs
      iexact He
    iapply HHC $$ %ci %cd %ev %Φ Hpre
    iexact HΦ
  · iintro %ci %cd %ev !> %Φ ⟨Hc, #Hs, He⟩ HΦ
    ihave Hpre : iprop(context.isContext ci cd ∗ statsCtxOkRaw ci ∗ rpcEvIs ev) $$ [Hc He]
    · isplitl [Hc]; · iexact Hc
      isplitl []; · iapply statsCtxOk_raw $$ Hs
      iexact He
    iapply HHR $$ %ci %cd %ev %Φ Hpre
    iexact HΦ

/-- **The converse of `grpcStatsHandlerOk_of_raw`**: `grpcStatsHandlerOkRaw` claims neither more nor less. -/
theorem grpcStatsHandlerOk_raw (h : GoInterface) :
    grpcStatsHandlerOk (GF := GF) h ⊢ grpcStatsHandlerOkRaw h := by
  iintro #H
  iunfold grpcStatsHandlerOk at H
  icases H with ⟨%hi, %hh, #HTC, #HTR, #HHC, #HHR⟩
  iunfold grpcStatsHandlerOkRaw
  iexists hi
  isplitr
  · ipureintro; exact hh
  imodintro
  isplitr
  · iintro %ci %cd %info !> %Φ ⟨Hc, #Hs, Hi⟩ HΦ
    ihave Hpre : iprop(context.isContext ci cd ∗ statsCtxOk ci ∗ connTagInfoIs info) $$ [Hc Hi]
    · isplitl [Hc]; · iexact Hc
      isplitl []; · iapply statsCtxOk_of_raw $$ Hs
      iexact Hi
    iapply HTC $$ %ci %cd %info %Φ Hpre
    inext
    iintro %ci' %vs ⟨Hc', #Hs', Hf⟩
    iapply HΦ
    isplitl [Hc']; · iexact Hc'
    isplitl []; · iapply statsCtxOk_raw $$ Hs'
    iexact Hf
  isplitr
  · iintro %ci %cd %info !> %Φ ⟨Hc, #Hs, Hi⟩ HΦ
    ihave Hpre : iprop(context.isContext ci cd ∗ statsCtxOk ci ∗ rpcTagInfoIs info) $$ [Hc Hi]
    · isplitl [Hc]; · iexact Hc
      isplitl []; · iapply statsCtxOk_of_raw $$ Hs
      iexact Hi
    iapply HTR $$ %ci %cd %info %Φ Hpre
    inext
    iintro %ci' %vs ⟨Hc', #Hs', Hf⟩
    iapply HΦ
    isplitl [Hc']; · iexact Hc'
    isplitl []; · iapply statsCtxOk_raw $$ Hs'
    iexact Hf
  isplitr
  · iintro %ci %cd %ev !> %Φ ⟨Hc, #Hs, He⟩ HΦ
    ihave Hpre : iprop(context.isContext ci cd ∗ statsCtxOk ci ∗ connEvIs ev) $$ [Hc He]
    · isplitl [Hc]; · iexact Hc
      isplitl []; · iapply statsCtxOk_of_raw $$ Hs
      iexact He
    iapply HHC $$ %ci %cd %ev %Φ Hpre
    iexact HΦ
  · iintro %ci %cd %ev !> %Φ ⟨Hc, #Hs, He⟩ HΦ
    ihave Hpre : iprop(context.isContext ci cd ∗ statsCtxOk ci ∗ rpcEvIs ev) $$ [Hc He]
    · isplitl [Hc]; · iexact Hc
      isplitl []; · iapply statsCtxOk_of_raw $$ Hs
      iexact He
    iapply HHR $$ %ci %cd %ev %Φ Hpre
    iexact HΦ

end rawlaws

end EtcdGrove
end Perennial

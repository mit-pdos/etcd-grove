/-
`otelgrpc.NewServerHandler` (`go.opentelemetry.io/contrib/instrumentation/google.golang.org/grpc/otelgrpc`,
`stats_handler.go`): **assumed** (trust boundary; translated names only).

Why it is true of otelgrpc: the handler's `TagRPC`/`TagConn` start a span over the context they are
given (`ctx` with values added: the tracer provider's, an SDK or no-op one), `HandleRPC`/`HandleConn`
record metrics and span events, under the providers' own locks, from any goroutine; none panics on
grpc's stats values, and none writes memory the program owns. That is grpc's `Grpc.statsOk`.

Users: the server's gRPC server options (`etcdserver/api/v3rpc/grpc.go`, `grpc.StatsHandler(otelgrpc.NewServerHandler(...))` when tracing is on). Requested by grpc-v3rpc (second pass, C-F2: what makes Kubernetes' and the
server's `WithStatsHandler` options `dialOptsOk_neutral`/the server's `StatsHandler.spec` usable).

Margin: the options are read only, each `srvOptOk` (2026-12-04, #81 grpc-otelopt, ledger: until then
the options were unconstrained, and `NewServerHandler(nil)` panics in `newConfig`; an option carrying
user code, a filter, an attribute function or a provider whose `Tracer` returns nil, makes the handler
run it); what the handler records is not modelled.
-/
module

public import SpecPlan.Spec.google_golang_org.grpc.Api
public import SpecPlan.Spec.PkgInit.go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace OtelGrpc

open Iris Iris.BI

/-- **An option `NewServerHandler` runs with** (persistent): an `optionFunc` (not nil) built by one
of the constructors etcd's `embed` passes, `WithPropagators(p)` with `p` nil or W3C trace context and
baggage (composed), or `WithTracerProvider(tp)` with `tp` nil or a provider whose tracers' `Start`
only adds OpenTelemetry's context values (otel's SDK provider): no user code (filter, attribute or
public-endpoint function) in it. The real tree defines it over the options' structure
(`Proof/.../otelgrpc/Defs.lean`, `otelSrvOptOk`). -/
opaque srvOptOk [GooseExts] [GooseSemantics] [GooseInterp] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] (o : GoInterface) : IProp GF := iprop(True)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `NewServerHandler(opts...)`, each option `srvOptOk`: a stats handler that only observes
(`Grpc.statsOk`). -/
def NewServerHandler.spec : Prop :=
  ∀ (opts : GoSlice) (vs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc ∗
      opts ↦*□ vs ∗ [∗list] v ∈ vs, srvOptOk v }}
    (App (Val (@! go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.NewServerHandler)) (Val #opts))
  {{ (h : GoInterface), RET #h; Grpc.statsOk h }}

end spec

end OtelGrpc
end EtcdGrove
end Perennial

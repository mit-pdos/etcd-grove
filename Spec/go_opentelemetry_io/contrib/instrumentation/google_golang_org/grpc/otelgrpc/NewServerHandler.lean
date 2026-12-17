/-
otelgrpc's `NewServerHandler(opts...)` (goose `trusted`: an `opaque` body; item 4, the server start): `v3rpc.Server`'s
stats handler when distributed tracing is on.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcServer
public import GeneratedProof.go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc
public import Proof.google_golang_org.grpc.InvGrpcStats
public import Proof.go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `otelgrpc.NewServerHandler(opts...)` (the options read-only, each one `otelSrvOptOk`) returns a stats handler
(`&serverHandler{…}` on its one return path, not nil) with `grpcStatsHandlerOk`: its four methods'
triples (`InvGrpcStats.lean`). (2026-11-06: that property includes that the span its `TagRPC` stores
under otel's key, its tracer's `Start`'s, an SDK or no-op span, is a span, `grpcRunCtx`'s
`trace.spanCtxOk`. 2026-12-04, #81 D2 §1, ledger: `grpcStatsHandlerOk` a definition, the four
triples, in place of an opaque `Prop`; the post was `⌜h ≠ nil ∧ grpcStatsHandlerOk h⌝`. 2026-12-04, #81
grpc-otelopt, ledger: the premise `[∗list] o ∈ os, otelSrvOptOk o`, `Defs.lean`; without it the axiom
was false: `NewServerHandler(nil)` panics in `newConfig`'s `o.apply(c)`, and an option carrying user
code makes the handler run it, `notes/axiom-review/otelgrpc-newserverhandler-options.md`.) (#94 dyn,
2026-12-15) The handler is stated at its dynamic type, a `*serverHandler` (otelgrpc v0.71.0
`stats_handler.go:55,91`: `h := &serverHandler{config: c}`, `return h`), so that `grpcStatsHandlerOk`'s
four triples are about `*serverHandler`'s methods, not an instance's choice (#94 pinS mw, 2026-12-16:
`TagConn`/`HandleConn` translated with their bodies, `TagRPC`/`HandleRPC` goose `trusted`, `opaque`; the
function itself an `opaque` body, the claim `NewServerHandler.implOk`: `notes/axiom-review/pinS-mw.md`).
(#94 pinS srvctx, 2026-12-16, ledger) The contexts `TagConn` and `TagRPC` return are `*valueCtx`s,
`*cancelCtx`s or `*timerCtx`s (`statsCtxOk`'s `grpcRunCtx`, `grpcSrvCtxTy`): `TagConn` returns its argument,
of that type by its precondition (`stats_handler.go:95-97`), `TagRPC`'s one return is `context.WithValue(…)`
(`:162`); its tracer's `Start` is handed `trace.ContextWithRemoteSpanContext(…)`, a `WithValue` (`:145-149`).
(#94 pin32 G2, 2026-12-17, ledger) One of the options sets the tracer provider (`otelSrvProvOpt`: etcd builds the
handler only with tracing on, with `TracerOptions` that include `WithTracerProvider`, etcd d3feef9bc
`server/etcdserver/api/v3rpc/grpc.go:67-68`, `server/embed/config_tracing.go:98-107`), so the spans in the
handler's contexts are the caller's provider's. -/
abbrev otelgrpc.NewServerHandler.spec : Prop :=
  ∀ (sl : GoSlice) (os : List GoInterface),
  {{ (sl ↦*□ os ∗ ([∗list] o ∈ os, otelSrvOptOk o) ∗ (∃ o, ⌜o ∈ os⌝ ∗ otelSrvProvOpt o) : IProp GF) }}
    (App (Val (@! go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.NewServerHandler))
      (Val #sl))
  {{ (h : GoInterface), RET #h; ∃ l : Loc, ⌜h = interface.mkOk (go.GoType.PointerType go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.serverHandler.ty) #l⌝ ∗
      grpcStatsHandlerOk (interface.mkOk (go.GoType.PointerType go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.serverHandler.ty) #l) }}

end spec

end EtcdGrove
end Perennial

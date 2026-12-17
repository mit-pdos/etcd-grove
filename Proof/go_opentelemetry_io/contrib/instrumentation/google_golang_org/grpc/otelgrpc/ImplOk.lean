/-
**otelgrpc's `NewServerHandler` over an `opaque` body** (etcd-grove#94 pinS mw, 2026-12-16; the N recipe,
coordinator-E 7742304004). `NewServerHandler` is goose `trusted`
(`Code/go_opentelemetry_io/contrib/instrumentation/google_golang_org/grpc/otelgrpc.toml`): its body is the
`opaque NewServerHandler.impl` (`TrustedCode/go_opentelemetry_io/contrib/instrumentation/google_golang_org/grpc/otelgrpc.lean`),
to which the package's `Assumptions` pin the entry (`FuncUnfold`). So are the two methods of the returned
`*serverHandler` its post claims that do work (`TagRPC`, `HandleRPC`: `opaque`, `MethodUnfold (ptr serverHandler)`);
the two trivial ones (`TagConn`, `HandleConn`) are translated with their bodies. `implSpec impl` is
`NewServerHandler.spec` with `impl` in place of the entry, the axiom `implOk` is `implSpec NewServerHandler.impl`,
and `NewServerHandler.wp_proof : NewServerHandler.spec` (`NewServerHandler.lean`) a theorem from it. No witness:
`notes/axiom-review/pinS-mw.md`.
-/
module

public import Spec.go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.NewServerHandler

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section stmts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `otelgrpc.NewServerHandler.spec` of the body `impl` in place of the table entry (etcd-grove#94 pinS mw), its
post over `trace.isSpanRaw` (`grpcStatsHandlerOkRaw`, #94 pin428 G2, 2026-12-16: the span in the contexts the
handler hands back is its own tracer's, otel's global provider's without a `WithTracerProvider` option, so not
under `trace.isSpan`'s caller-supplied disjunct; the same facts, `grpcStatsHandlerOk_of_raw`). -/
abbrev otelgrpc.NewServerHandler.implSpec (impl : val) : Prop :=
  ∀ (sl : GoSlice) (os : List GoInterface),
  {{ (sl ↦*□ os ∗ [∗list] o ∈ os, otelSrvOptOk o : IProp GF) }}
    (App (Val impl) (Val #sl))
  {{ (h : GoInterface), RET #h; ∃ l : Loc, ⌜h = interface.mkOk (go.GoType.PointerType go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.serverHandler.ty) #l⌝ ∗
      grpcStatsHandlerOkRaw (interface.mkOk (go.GoType.PointerType go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.serverHandler.ty) #l) }}

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Trust boundary** (item 4, the server start): `NewServerHandler` applies its options
(`otelgrpc.Option`: an interface with an unexported method, so otelgrpc's own, which set its
configuration; each `otelSrvOptOk`, since 2026-12-04, #81 grpc-otelopt: an `optionFunc` leaving the
configuration `newConfig` built from otel's global providers unchanged, or setting its propagators to
W3C trace context and baggage, or its tracer provider to one whose tracers' `Start` meets the context
triple of `otelTracerOk`; a nil option panics in `newConfig`, an option carrying user code makes the
handler run it, `notes/axiom-review/otelgrpc-newserverhandler-options.md`) and returns a `*serverHandler`, never nil (its one `return h`, of
`h := &serverHandler{config: c}`, otelgrpc v0.71.0 `stats_handler.go:55,91`; the meters' errors are
handled and fall through): `grpcStatsHandlerOk` of it (stated over `trace.isSpanRaw`,
`grpcStatsHandlerOkRaw`, #94 pin428 G2) (since 2026-12-04, #81 D2 §1, a definition: the
four triples of `InvGrpcStats.lean`). Its `TagConn` returns its context and its `HandleConn` does nothing
(`stats_handler.go:95-101`); its `TagRPC` (`:104-163`) extracts the propagated span context and baggage
(`WithValue` at otel's keys), starts a span with its tracer (etcd's provider: an SDK or no-op span) and
returns `context.WithValue` of the result at otelgrpc's `gRPCContextKey{}`: no other key, no cancellation;
its `HandleRPC` (`:166-182`, `handleRPC` `:320-448`) reads the event (for the server's: `InHeader`'s
`LocalAddr.String()`, `End`'s error through `status.FromError`, its times) and the context (`Value` at
otelgrpc's key, the span), sets the span's attributes, status and end, and records the duration on its
histograms; none stops a call. -/
axiom otelgrpc.NewServerHandler.implOk [_root_.Perennial.go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.Assumptions] [_root_.Perennial.context.Assumptions] :
    otelgrpc.NewServerHandler.implSpec (GF := GF) (hG := hG)
      go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.NewServerHandler.impl

end axioms

end EtcdGrove
end Perennial

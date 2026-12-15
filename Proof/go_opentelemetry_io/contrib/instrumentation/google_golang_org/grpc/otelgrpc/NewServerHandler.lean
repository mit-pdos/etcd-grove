/-
Trust boundary: otelgrpc's `NewServerHandler` (an axiom; see `Spec/go_opentelemetry_io/contrib/instrumentation/google_golang_org/grpc/otelgrpc/NewServerHandler.lean`).
-/
module

public import Spec.go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.NewServerHandler

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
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
handled and fall through): `grpcStatsHandlerOk` of it (since 2026-12-04, #81 D2 §1, a definition: the
four triples of `InvGrpcStats.lean`). Its `TagConn` returns its context and its `HandleConn` does nothing
(`stats_handler.go:95-101`); its `TagRPC` (`:104-163`) extracts the propagated span context and baggage
(`WithValue` at otel's keys), starts a span with its tracer (etcd's provider: an SDK or no-op span) and
returns `context.WithValue` of the result at otelgrpc's `gRPCContextKey{}`: no other key, no cancellation;
its `HandleRPC` (`:166-182`, `handleRPC` `:320-448`) reads the event (for the server's: `InHeader`'s
`LocalAddr.String()`, `End`'s error through `status.FromError`, its times) and the context (`Value` at
otelgrpc's key, the span), sets the span's attributes, status and end, and records the duration on its
histograms; none stops a call. -/
axiom otelgrpc.NewServerHandler.wp_proof [_root_.Perennial.context.Assumptions] : otelgrpc.NewServerHandler.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

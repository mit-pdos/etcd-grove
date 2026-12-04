/-
otelgrpc's `NewServerHandler(opts...)` (names only; item 4, the server start): `v3rpc.Server`'s
stats handler when distributed tracing is on.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcServer
public import GeneratedProof.go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc
public import Proof.google_golang_org.grpc.InvGrpcStats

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

/-- `otelgrpc.NewServerHandler(opts...)` (the options read-only) returns a stats handler
(`&serverHandler{…}` on its one return path, not nil) with `grpcStatsHandlerOk`: its four methods'
triples (`InvGrpcStats.lean`). (2026-11-06: that property includes that the span its `TagRPC` stores
under otel's key, its tracer's `Start`'s, an SDK or no-op span, is a span, `grpcRunCtx`'s
`trace.spanCtxOk`. 2026-12-04, #81 D2 §1, ledger: `grpcStatsHandlerOk` a definition, the four
triples, in place of an opaque `Prop`; the post was `⌜h ≠ nil ∧ grpcStatsHandlerOk h⌝`.) -/
abbrev otelgrpc.NewServerHandler.spec : Prop :=
  ∀ (sl : GoSlice) (os : List GoInterface),
  {{ (sl ↦*□ os : IProp GF) }}
    (App (Val (@! go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.NewServerHandler))
      (Val #sl))
  {{ (h : GoInterface), RET #h; grpcStatsHandlerOk h }}

end spec

end EtcdGrove
end Perennial

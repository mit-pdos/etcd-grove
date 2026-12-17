/-
`otelgrpc.WithTracerProvider(tp)` (otelgrpc v0.71.0 `config.go:159-165`, translated with its body; grpc-otelopt,
2026-12-04, #81): one of the options etcd's `embed` passes to `NewServerHandler` (through
`ServerConfig.TracerOptions`).
-/
module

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

/-- `otelgrpc.WithTracerProvider(tp)`, `tp` nil or a provider `otelTracerProviderOk` (etcd's `embed`: an SDK provider, `sdktrace.NewTracerProvider(...)`), returns an option `otelSrvOptOk`: its closure sets the
configuration's `TracerProvider` to `tp` when `tp` is not nil, and does nothing otherwise; for a non-nil `tp` the
option sets the provider (`otelSrvProvOpt`, #94 pin32 G2, 2026-12-17: what `NewServerHandler` asks of one of its
options). -/
abbrev otelgrpc.WithTracerProvider.spec : Prop :=
  ∀ (tp : GoInterface),
  {{ (⌜tp = GoInterface.nil⌝ ∨ otelTracerProviderOk tp : IProp GF) }}
    (App (Val (@! go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.WithTracerProvider))
      (Val #tp))
  {{ (o : GoInterface), RET #o; otelSrvOptOk o ∗ (⌜tp = GoInterface.nil⌝ ∨ otelSrvProvOpt o) }}

end spec

end EtcdGrove
end Perennial

/-
`otelgrpc.WithPropagators(p)` (otelgrpc v0.71.0 `config.go:129-135`, translated with its body; grpc-otelopt,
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

/-- `otelgrpc.WithPropagators(p)`, `p` nil or a propagator `otelPropagatorOk` (etcd's `embed`: the composition of `TraceContext{}` and `Baggage{}`), returns an option `otelSrvOptOk`: its closure sets the
configuration's `Propagators` to `p` when `p` is not nil, and does nothing otherwise. -/
abbrev otelgrpc.WithPropagators.spec : Prop :=
  ∀ (p : GoInterface),
  {{ (⌜p = GoInterface.nil⌝ ∨ otelPropagatorOk p : IProp GF) }}
    (App (Val (@! go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.WithPropagators))
      (Val #p))
  {{ (o : GoInterface), RET #o; otelSrvOptOk o }}

end spec

end EtcdGrove
end Perennial

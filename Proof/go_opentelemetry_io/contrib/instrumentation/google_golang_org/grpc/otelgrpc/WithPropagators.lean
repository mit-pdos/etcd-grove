/-
Proof of `Spec/go_opentelemetry_io/contrib/instrumentation/google_golang_org/grpc/otelgrpc/WithPropagators.lean` over the translated body (otelgrpc v0.71.0
`config.go:129-135`; grpc-otelopt, 2026-12-04, #81).
-/
module

public import Spec.go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.WithPropagators

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.Assumptions]

set_option goose.wp.extras true in
theorem otelgrpc.WithPropagators.wp_proof : otelgrpc.WithPropagators.spec (GF := GF) (hG := hG) := by
  intro p
  wp_start as #Hp
  iapply wp_fupd
  wp_auto
  ipersist p
  imodintro
  iapply HΦ
  unfold otelSrvOptOk
  iexists _
  isplitr
  · ipureintro; rw [recv_eq_func_mk]
  imodintro
  iintro %c %cv
  imodintro
  iintro %Ψ Hc HΨ
  rcases p with pi | _
  · icases Hp with (%Hnil | #Hok)
    · cases Hnil
    wp_auto
    iapply HΨ
    iexists _
    iframe
    iunfold otelCfgStep
    iright
    ileft
    iexists _
    iframe #
    ipureintro; rfl
  · -- `p` nil: the closure does nothing
    wp_auto
    iapply HΨ
    iexists cv
    iframe
    iunfold otelCfgStep
    ileft
    ipureintro; rfl

end proof

end EtcdGrove
end Perennial

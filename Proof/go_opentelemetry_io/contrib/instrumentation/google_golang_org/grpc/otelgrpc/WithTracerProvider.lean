/-
Proof of `Spec/go_opentelemetry_io/contrib/instrumentation/google_golang_org/grpc/otelgrpc/WithTracerProvider.lean` over the translated body (otelgrpc v0.71.0
`config.go:159-165`; grpc-otelopt, 2026-12-04, #81).
-/
module

public import Spec.go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.WithTracerProvider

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
theorem otelgrpc.WithTracerProvider.wp_proof : otelgrpc.WithTracerProvider.spec (GF := GF) (hG := hG) := by
  intro tp
  wp_start as #Hp
  iapply wp_fupd
  wp_auto
  ipersist tp
  imodintro
  iapply HΦ
  isplitr
  · unfold otelSrvOptOk
    iexists _
    isplitr
    · ipureintro; rw [recv_eq_func_mk]
    imodintro
    iintro %c %cv
    imodintro
    iintro %Ψ Hc HΨ
    rcases tp with tpi | _
    · icases Hp with (%Hnil | #Hok)
      · cases Hnil
      wp_auto
      iapply HΨ
      iexists _
      iframe
      iunfold otelCfgStep
      iright
      iright
      iexists _
      iframe #
      ipureintro; rfl
    · -- `tp` nil: the closure does nothing
      wp_auto
      iapply HΨ
      iexists cv
      iframe
      iunfold otelCfgStep
      ileft
      ipureintro; rfl
  · -- (#94 pin32 G2) a non-nil `tp`: the option sets the provider
    rcases tp with tpi | _
    · icases Hp with (%Hnil | #Hok)
      · cases Hnil
      iright
      unfold otelSrvProvOpt
      iexists _
      isplitr
      · ipureintro; rw [recv_eq_func_mk]
      imodintro
      iintro %c %cv
      imodintro
      iintro %Ψ Hc HΨ
      wp_auto
      iapply HΨ
      iexists _
      iframe
      iframe #
    · ileft; ipureintro; rfl

end proof

end EtcdGrove
end Perennial

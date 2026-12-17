/-
otelgrpc's `NewServerHandler`, from its trust-boundary axiom `otelgrpc.NewServerHandler.implOk` (`ImplOk.lean`; see `Spec/go_opentelemetry_io/contrib/instrumentation/google_golang_org/grpc/otelgrpc/NewServerHandler.lean`).
-/
module

public import Proof.go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.ImplOk
public import Spec.go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.NewServerHandler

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

/-- `otelgrpc.NewServerHandler.spec` from its trust-boundary axiom `otelgrpc.NewServerHandler.implOk` (`ImplOk.lean`)
on the body the `Assumptions` pin the entry to (etcd-grove#94 pinS mw, 2026-12-16; until then this was the axiom), its
handler's `grpcStatsHandlerOkRaw` made `grpcStatsHandlerOk` (`grpcStatsHandlerOk_of_raw`, #94 pin428 G2). -/
theorem otelgrpc.NewServerHandler.wp_proof [_root_.Perennial.context.Assumptions] :
    otelgrpc.NewServerHandler.spec (GF := GF) (hG := hG) := by
  unfold otelgrpc.NewServerHandler.spec
  simp only [func_unfold]
  intro sl os
  iintro %Φ Hpre HΦ
  ihave Himpl := otelgrpc.NewServerHandler.implOk (GF := GF) (hG := hG) sl os
  iapply Himpl $$ %Φ Hpre
  inext
  iintro %h ⟨%l, %hl, #Hh⟩
  iapply HΦ
  iexists l
  isplitr
  · ipureintro; exact hl
  · iapply grpcStatsHandlerOk_of_raw $$ Hh

end proof

end EtcdGrove
end Perennial

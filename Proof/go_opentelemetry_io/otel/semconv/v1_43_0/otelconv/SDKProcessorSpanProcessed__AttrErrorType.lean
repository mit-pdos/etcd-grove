/-
Proof of `Spec/go_opentelemetry_io/otel/semconv/v1_43_0/otelconv/SDKProcessorSpanProcessed__AttrErrorType.lean` over the real code (real start-up's initializers, 2026-12-24).
-/
module

public import Spec.go_opentelemetry_io.otel.semconv.v1_43_0.otelconv.SDKProcessorSpanProcessed__AttrErrorType

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_opentelemetry_io.otel.semconv.v1_43_0.otelconv.Assumptions]

theorem otel.otelconv.SDKProcessorSpanProcessed.AttrErrorType.wp_proof : otel.otelconv.SDKProcessorSpanProcessed.AttrErrorType.spec (GF := GF) (hG := hG) := by
  intro r v
  wp_start
  haveI : go.NotInterface go.string := ⟨trivial⟩
  repeat (first | wp_auto | (wp_method_call; wp_call) | (wp_func_call; wp_call))
  iapply HΦ
  ipureintro
  exact ⟨rfl, rfl⟩

end proof

end EtcdGrove
end Perennial

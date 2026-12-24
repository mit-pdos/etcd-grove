/-
Proof of `Spec/go_opentelemetry_io/otel/metric/WithDescription.lean` over the real code (real start-up's initializers, 2026-12-24).
-/
module

public import Spec.go_opentelemetry_io.otel.metric.WithDescription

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
variable [package_sem : go_opentelemetry_io.otel.metric.Assumptions]

theorem otel.metric.WithDescription.wp_proof : otel.metric.WithDescription.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start
  repeat (first | wp_auto | (wp_method_call; wp_call) | (wp_func_call; wp_call))
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

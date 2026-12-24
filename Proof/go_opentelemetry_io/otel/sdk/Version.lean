/-
Proof of `Spec/go_opentelemetry_io/otel/sdk/Version.lean` over the real code (real start-up's initializers, 2026-12-24).
-/
module

public import Spec.go_opentelemetry_io.otel.sdk.Version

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
variable [package_sem : go_opentelemetry_io.otel.sdk.Assumptions]

theorem otel.sdk.Version.wp_proof : otel.sdk.Version.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

/-
The proof of `MustPattern.spec` over the real code. Lean-first (real start-up, 2026-12-24).
-/
module

public import Spec.github_com.grpc_ecosystem.grpc_gateway.v2.runtime.MustPattern

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove.gateway

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.grpc_ecosystem.grpc_gateway.v2.runtime.Assumptions]

theorem MustPattern.wp_proof : MustPattern.spec (GF := GF) (hG := hG) := by
  intro p
  wp_start as -
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove.gateway
end Perennial

/-
The proof of `Spec/google_golang_org/grpc/isWhitelistedHeader.lean`: the switch's two cases.
-/
module

public import Spec.google_golang_org.grpc.isWhitelistedHeader

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.isWhitelistedHeader.wp_proof : grpc.isWhitelistedHeader.spec (GF := GF) (hG := hG) := by
  intro h
  wp_start as -
  wp_auto
  by_cases h1 : h = go!"user-agent"
  · subst h1
    wp_auto
    rw [show decide (go!"user-agent" ∈ grpcHdr.whitelistedHdrs) = true by decide]
    iapply HΦ; itrivial
  by_cases h2 : h = go!":authority"
  · subst h2
    wp_auto
    rw [show decide (go!":authority" ∈ grpcHdr.whitelistedHdrs) = true by decide]
    iapply HΦ; itrivial
  repeat (first | wp_auto | simp only [h1, h2, decide_false])
  rw [show decide (h ∈ grpcHdr.whitelistedHdrs) = false by
    simp [grpcHdr.whitelistedHdrs, h1, h2]]
  iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial

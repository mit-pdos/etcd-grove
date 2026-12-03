/-
The proof of `passthroughResolver.Close` (`Spec/google_golang_org/grpc/internal/resolver/passthrough/passthroughResolver__Close.lean`).
-/
module

public import Spec.google_golang_org.grpc.internal.resolver.passthrough.passthroughResolver__Close

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.internal.resolver.passthrough.Assumptions]
variable [resolver_sem : google_golang_org.grpc.resolver.Assumptions]

open google_golang_org.grpc.internal.resolver.passthrough (passthroughBuilder passthroughResolver)

theorem grpc.internal.resolver.passthrough.passthroughResolver.Close.wp_proof :
    grpc.internal.resolver.passthrough.passthroughResolver.Close.spec (GF := GF) (hG := hG) := by
  intro r
  wp_start
  iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial

/-
The proof of `passthroughResolver.ResolveNow` (`Spec/google_golang_org/grpc/internal/resolver/passthrough/passthroughResolver__ResolveNow.lean`).
-/
module

public import Spec.google_golang_org.grpc.internal.resolver.passthrough.passthroughResolver__ResolveNow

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

theorem grpc.internal.resolver.passthrough.passthroughResolver.ResolveNow.wp_proof :
    grpc.internal.resolver.passthrough.passthroughResolver.ResolveNow.spec (GF := GF) (hG := hG) := by
  intro r o
  wp_start
  iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial

/-
The proof of `Spec/google_golang_org/grpc/status/New.lean`, over grpc's translated `status` and
`internal/status` (`status.New.wp_proofStatusAt`).
-/
module

public import Spec.google_golang_org.grpc.status.New
public import Proof.google_golang_org.grpc.internal.status.Methods

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [status_sem : google_golang_org.grpc.status.Assumptions]

/-- `status.New(c, msg)` is `internal/status.New(c, msg)`. -/
theorem status.New.wp_proof : status.New.spec (GF := GF) (hG := hG) :=
  fun c msg => status.New.wp_proofStatusAt c msg

end proof

end EtcdGrove
end Perennial

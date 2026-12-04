/-
`(*status.Status).Message()` of a read-only status returns its message: proved over grpc's translated
`internal/status` (`wp_Status_Message_ro`; #81 stage A12).
-/
module

public import Spec.google_golang_org.grpc.status.Status__Message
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
variable [package_sem : google_golang_org.grpc.internal.status.Assumptions]

/-- `s.Message()` of a read-only status of message `m` returns `m` (`wp_Status_Message_ro`). -/
theorem status.Status.Message.wp_proof : status.Status.Message.spec (GF := GF) (hG := hG) :=
  fun s c m => wp_Status_Message_ro s c m

end proof

end EtcdGrove
end Perennial

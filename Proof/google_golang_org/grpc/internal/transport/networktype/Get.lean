/-
The proof of `networktype.Get` of an address with no attributes
(`Spec/google_golang_org/grpc/internal/transport/networktype/Get.lean`), over
`(*attributes.Attributes).Value`'s spec.
-/
module

public import Spec.google_golang_org.grpc.internal.transport.networktype.Get
public import Spec.google_golang_org.grpc.attributes.Attributes__Value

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
variable [package_sem : google_golang_org.grpc.internal.transport.networktype.Assumptions]
variable [attributes_sem : google_golang_org.grpc.attributes.Assumptions]

theorem networktype.Get.wp_proof
    (wp_Value : attributes.Attributes.Value.spec (GF := GF) (hG := hG)) :
    networktype.Get.spec (GF := GF) (hG := hG) := by
  intro a
  wp_start as %ha
  ihave #Hattr : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.attributes $$ []
  · iPkgInit
  wp_auto
  rw [ha]
  wp_apply wp_Value as %v %hv
  · ipureintro; rfl
  subst hv
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

/-
The proof of `(*attributes.Attributes).Equal` of two `nil` sets
(`Spec/google_golang_org/grpc/attributes/Attributes__Equal.lean`).
-/
module

public import Spec.google_golang_org.grpc.attributes.Attributes__Equal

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
variable [package_sem : google_golang_org.grpc.attributes.Assumptions]

theorem attributes.Attributes.Equal.wp_proof :
    attributes.Attributes.Equal.spec (GF := GF) (hG := hG) := by
  intro a o
  wp_start as ⟨%ha, %ho⟩
  subst ha ho
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

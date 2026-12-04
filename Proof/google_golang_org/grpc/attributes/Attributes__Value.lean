/-
The proof of `(*attributes.Attributes).Value` of a `nil` attribute set
(`Spec/google_golang_org/grpc/attributes/Attributes__Value.lean`), over its translated body.
-/
module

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
variable [package_sem : google_golang_org.grpc.attributes.Assumptions]

theorem attributes.Attributes.Value.wp_proof :
    attributes.Attributes.Value.spec (GF := GF) (hG := hG) := by
  intro a key
  wp_start as %ha
  subst ha
  wp_auto
  wp_for
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

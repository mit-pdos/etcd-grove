/-
The proof of `Spec/google_golang_org/protobuf/proto/modelOfTyped.lean`: the dynamic type's method set has
the nine methods of `pbModelMessage` (the premise), so the comma-ok assertion succeeds. As
`modelOfRecord`'s.
-/
module

public import Spec.google_golang_org.protobuf.proto.modelOfTyped

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]

theorem proto.modelOfTyped.wp_proof : proto.modelOfTyped.spec (GF := GF) (hG := hG) := by
  intro T v h1
  wp_start as #Hinit
  wp_auto
  simp only [h1, ↓reduceIte]
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

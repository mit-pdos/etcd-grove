/-
The proof of `Spec/google_golang_org/grpc/timeoutUnitToDuration.lean`: the switch's six cases.
-/
module

public import Spec.google_golang_org.grpc.timeoutUnitToDuration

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

theorem grpc.timeoutUnitToDuration.wp_proof :
    grpc.timeoutUnitToDuration.spec (GF := GF) (hG := hG) := by
  intro u
  wp_start as -
  wp_auto
  by_cases h1 : u = W8 72
  · subst h1; wp_auto
    rw [show grpcHdr.timeoutUnitDur (W8 72) = some (W64 3600000000000) by simp [grpcHdr.timeoutUnitDur]]
    simp only [Option.getD_some, Option.isSome_some]
    iapply HΦ; itrivial
  by_cases h2 : u = W8 77
  · subst h2; wp_auto
    rw [show grpcHdr.timeoutUnitDur (W8 77) = some (W64 60000000000) by simp [grpcHdr.timeoutUnitDur]]
    simp only [Option.getD_some, Option.isSome_some]
    iapply HΦ; itrivial
  by_cases h3 : u = W8 83
  · subst h3; wp_auto
    rw [show grpcHdr.timeoutUnitDur (W8 83) = some (W64 1000000000) by simp [grpcHdr.timeoutUnitDur]]
    simp only [Option.getD_some, Option.isSome_some]
    iapply HΦ; itrivial
  by_cases h4 : u = W8 109
  · subst h4; wp_auto
    rw [show grpcHdr.timeoutUnitDur (W8 109) = some (W64 1000000) by simp [grpcHdr.timeoutUnitDur]]
    simp only [Option.getD_some, Option.isSome_some]
    iapply HΦ; itrivial
  by_cases h5 : u = W8 117
  · subst h5; wp_auto
    rw [show grpcHdr.timeoutUnitDur (W8 117) = some (W64 1000) by simp [grpcHdr.timeoutUnitDur]]
    simp only [Option.getD_some, Option.isSome_some]
    iapply HΦ; itrivial
  by_cases h6 : u = W8 110
  · subst h6; wp_auto
    rw [show grpcHdr.timeoutUnitDur (W8 110) = some (W64 1) by simp [grpcHdr.timeoutUnitDur]]
    simp only [Option.getD_some, Option.isSome_some]
    iapply HΦ; itrivial
  have hn : grpcHdr.timeoutUnitDur u = none := by
    simp only [grpcHdr.timeoutUnitDur]
    simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
  repeat (first | wp_auto | simp only [h1, h2, h3, h4, h5, h6, decide_false])
  rw [hn]
  simp only [Option.getD_none, Option.isSome_none]
  rw [show zero_val w64 = W64 0 from rfl, show zero_val Bool = false from rfl]
  iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial

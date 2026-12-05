/-
The proof of `Spec/google_golang_org/grpc/modelChoose.lean` over the trusted model
(`TrustedCode/google_golang_org/grpc.lean`): an arbitrary `uint64` compared with `0`.
-/
module

public import Spec.google_golang_org.grpc.modelChoose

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
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.modelChoose.wp_proof : grpc.modelChoose.spec (GF := GF) (hG := hG) := by
  wp_start as -
  wp_apply wp_ArbitraryInt as %i _
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

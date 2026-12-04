/-
The proof of `grpc.ccResolverWrapper.ReportError`
(`Spec/google_golang_org/grpc/ccResolverWrapper__ReportError.lean`): `update`'s spec at a `nil` slice.
-/
module

public import Spec.google_golang_org.grpc.ccResolverWrapper__ReportError
public import Spec.google_golang_org.grpc.ccResolverWrapper__update

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]
variable [π : NetProtoGS]

theorem grpc.ccResolverWrapper.ReportError.wp_proof
    (wp_update : grpc.ccResolverWrapper.update.spec (GF := GF) (hG := hG)) :
    grpc.ccResolverWrapper.ReportError.spec (GF := GF) (hG := hG) := by
  intro ccr cc addrs err
  wp_start as ⟨#Hccr, #Hdok⟩
  wp_auto
  ihave Hnil0 := ownSlice_nil (V := google_golang_org.grpc.resolver.Address) (GF := GF) (DFrac.own 1)
  wp_apply wp_update $$ [$Hccr $Hdok $Hnil0] as -
  · ipureintro; simp
  try wp_auto
  iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial

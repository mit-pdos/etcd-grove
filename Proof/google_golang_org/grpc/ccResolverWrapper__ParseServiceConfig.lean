/-
The proof of `grpc.ccResolverWrapper.ParseServiceConfig`
(`Spec/google_golang_org/grpc/ccResolverWrapper__ParseServiceConfig.lean`).
-/
module

public import Spec.google_golang_org.grpc.ccResolverWrapper__ParseServiceConfig
public import Spec.google_golang_org.grpc.parseServiceConfig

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

theorem grpc.ccResolverWrapper.ParseServiceConfig.wp_proof
    (wp_parse : grpc.parseServiceConfig.spec (GF := GF) (hG := hG)) :
    grpc.ccResolverWrapper.ParseServiceConfig.spec (GF := GF) (hG := hG) := by
  intro ccr conn d js
  wp_start as ⟨#Hcc, #Hd, %Hjs⟩
  wp_auto
  iStructNamedPrefix Hd "d"
  wp_auto
  wp_apply wp_parse as %p ⟨%Hp, #Hsc⟩
  · ipureintro; exact Hjs
  iapply HΦ
  iframe #
  ipureintro; exact Hp

end proof

end EtcdGrove
end Perennial

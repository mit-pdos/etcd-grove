/-
The proof of `grpc.ccResolverWrapper.NewAddress`
(`Spec/google_golang_org/grpc/ccResolverWrapper__NewAddress.lean`): `errors.New`, then `update`'s spec.
-/
module

public import Spec.google_golang_org.grpc.ccResolverWrapper__NewAddress
public import Spec.google_golang_org.grpc.ccResolverWrapper__update
public import Perennial.Spec.errors.New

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

theorem grpc.ccResolverWrapper.NewAddress.wp_proof
    (wp_update : grpc.ccResolverWrapper.update.spec (GF := GF) (hG := hG))
    (wp_New : _root_.Perennial.errors.New.spec (GF := GF) (hG := hG)) :
    grpc.ccResolverWrapper.NewAddress.spec (GF := GF) (hG := hG) := by
  intro ccr cc addrs sl dq ads
  wp_start as ⟨#Hccr, #Hdok, Hsl, %Hin⟩
  ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  wp_auto
  wp_if_destruct
  · -- nil: `update` is given an empty slice, and the caller keeps its own
    wp_apply wp_slice_literal (V := google_golang_org.grpc.resolver.Address) []
    isplitr
    · ipureintro; rfl
    iintro %sle ⟨Hsle, -⟩
    try wp_auto
    wp_apply wp_New as %e ⟨%_, #_⟩
    try wp_auto
    wp_apply wp_update $$ [$Hccr $Hdok $Hsle] as -
    · ipureintro; intro a ha; cases ha
    try wp_auto
    iapply HΦ; iframe
  · wp_apply wp_New as %e ⟨%_, #_⟩
    try wp_auto
    wp_apply wp_update $$ [$Hccr $Hdok $Hsl] as Hsl
    · ipureintro; exact Hin
    try wp_auto
    iapply HΦ; iframe

end proof

end EtcdGrove
end Perennial

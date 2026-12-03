/-
The proof of `passthroughBuilder.Build` (`Spec/google_golang_org/grpc/internal/resolver/passthrough/passthroughBuilder__Build.lean`).
-/
module

public import Spec.google_golang_org.grpc.internal.resolver.passthrough.passthroughBuilder__Build
public import Spec.google_golang_org.grpc.internal.resolver.passthrough.passthroughResolver__start
public import Spec.google_golang_org.grpc.internal.resolver.passthrough.passthroughResolver__ResolveNow
public import Spec.google_golang_org.grpc.internal.resolver.passthrough.passthroughResolver__Close
public import Spec.google_golang_org.grpc.resolver.Target__Endpoint
public import Perennial.Spec.errors.New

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
variable [package_sem : google_golang_org.grpc.internal.resolver.passthrough.Assumptions]
variable [resolver_sem : google_golang_org.grpc.resolver.Assumptions]

open google_golang_org.grpc.internal.resolver.passthrough (passthroughBuilder passthroughResolver)

theorem grpc.internal.resolver.passthrough.passthroughBuilder.Build.wp_proof
    (wp_Endpoint : resolver.Target.Endpoint.spec (GF := GF) (hG := hG))
    (wp_start : grpc.internal.resolver.passthrough.passthroughResolver.start.spec (GF := GF) (hG := hG))
    (wp_ResolveNow : grpc.internal.resolver.passthrough.passthroughResolver.ResolveNow.spec (GF := GF) (hG := hG))
    (wp_Close : grpc.internal.resolver.passthrough.passthroughResolver.Close.spec (GF := GF) (hG := hG))
    (wp_New : _root_.Perennial.errors.New.spec (GF := GF) (hG := hG)) :
    grpc.internal.resolver.passthrough.passthroughBuilder.Build.spec (GF := GF) (hG := hG) := by
  intro p pt ccv opts addrs
  wp_start as ⟨#Hcc, %Hin⟩
  ihave #Hres : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.resolver $$ []
  · iPkgInit
  ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  wp_auto
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType google_golang_org.grpc.resolver.Target.ty)
    (m := go!"Endpoint")]
  wp_auto
  wp_apply wp_Endpoint
  wp_if_destruct
  · wp_if_destruct
    · wp_apply wp_New as %e ⟨%_, #He⟩
      iapply HΦ
      isplitr
      · ipureintro; intro h; exact absurd ‹targetEndpoint pt = []› h
      iright
      iexists e
      isplitr
      · ipureintro; rfl
      iunfold fmt.stringMethodSpec
      iintro !> %Ψ HΨ
      iapply He
      inext
      iapply HΨ
    ·
      wp_apply wp_start $$ [$«$r0»] as Hr
      · iframe #
        ipureintro; exact Hin
      iapply HΦ
      isplitr
      · ipureintro; intro _; rfl
      ileft
      isplitr
      · ipureintro; rfl
      iintro %S HS
      iunfold grpcResolverBuilt
      iexists ⟨go.GoType.PointerType passthroughResolver.ty, #«$r0_ptr»⟩
      isplitr
      · ipureintro; rfl
      isplitr
      · iintro !> %o !> %Ψ - HΨ
        wp_apply wp_ResolveNow
        iapply HΨ; itrivial
      iintro %Ψ HΨ
      wp_apply wp_Close
      iapply HΨ; iexact HS
  ·
    wp_apply wp_start $$ [$«$r0»] as Hr
    · iframe #
      ipureintro; exact Hin
    iapply HΦ
    isplitr
    · ipureintro; intro _; rfl
    ileft
    isplitr
    · ipureintro; rfl
    iintro %S HS
    iunfold grpcResolverBuilt
    iexists ⟨go.GoType.PointerType passthroughResolver.ty, #«$r0_ptr»⟩
    isplitr
    · ipureintro; rfl
    isplitr
    · iintro !> %o !> %Ψ - HΨ
      wp_apply wp_ResolveNow
      iapply HΨ; itrivial
    iintro %Ψ HΨ
    wp_apply wp_Close
    iapply HΨ; iexact HS

end proof

end EtcdGrove
end Perennial

/-
The proof of `passthroughResolver.start` (`Spec/google_golang_org/grpc/internal/resolver/passthrough/passthroughResolver__start.lean`).
-/
module

public import Spec.google_golang_org.grpc.internal.resolver.passthrough.passthroughResolver__start
public import Spec.google_golang_org.grpc.resolver.Target__Endpoint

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

theorem grpc.internal.resolver.passthrough.passthroughResolver.start.wp_proof
    (wp_Endpoint : resolver.Target.Endpoint.spec (GF := GF) (hG := hG)) :
    grpc.internal.resolver.passthrough.passthroughResolver.start.spec (GF := GF) (hG := hG) := by
  intro r dq pr addrs
  wp_start as ⟨Hr, #Hcc, %Hin⟩
  ihave #Hres : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.resolver $$ []
  · iPkgInit
  icases typedPointsto_not_null_dup _ _ _ $$ Hr with ⟨Hr, %Hnn⟩
  iStructNamedPrefix Hr "f"
  wp_auto
  rw [MethodUnfold.method_unfold (t := go.GoType.PointerType google_golang_org.grpc.resolver.Target.ty)
    (m := go!"Endpoint")]
  wp_auto
  wp_apply wp_Endpoint
  wp_apply wp_slice_literal (V := google_golang_org.grpc.resolver.Address)
    [({ (zeroValDef : google_golang_org.grpc.resolver.Address) with Addr' := targetEndpoint pr.target' })]
  isplitr
  · ipureintro; rfl
  iintro %sl1 ⟨Hsl1, -⟩
  wp_auto
  ipersist Hsl1
  iunfold grpcResolverCCOk at Hcc
  icases Hcc with ⟨%ii, %Hii, %_, #HU, #HP⟩
  rw [Hii]
  wp_apply HU
  · iunfold grpcStateOk
    iexists _, []
    iframe #
    isplitr
    · ipureintro
      intro a ha
      rw [List.mem_singleton.mp ha]
      exact ⟨Hin, rfl, rfl, rfl⟩
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply BigSepL.bigSepL_nil.2; iempintro
    iunfold grpcScOk; ileft; ipureintro; rfl
  iintro %err -
  wp_auto
  iapply HΦ
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef]
  rw [Hii]
  iframe

end proof

end EtcdGrove
end Perennial

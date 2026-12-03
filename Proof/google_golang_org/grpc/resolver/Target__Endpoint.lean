/-
The proof of `resolver.Target.Endpoint` (`Spec/google_golang_org/grpc/resolver/Target__Endpoint.lean`),
over Perennial's `strings.TrimPrefix`.
-/
module

public import Spec.google_golang_org.grpc.resolver.Target__Endpoint
public import Perennial.Spec.strings.TrimPrefix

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
variable [package_sem : google_golang_org.grpc.resolver.Assumptions]

theorem resolver.Target.Endpoint.wp_proof
    (wp_TrimPrefix : _root_.Perennial.strings.TrimPrefix.spec (GF := GF) (hG := hG)) :
    resolver.Target.Endpoint.spec (GF := GF) (hG := hG) := by
  intro t
  wp_start
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  wp_auto
  wp_if_destruct
  · wp_apply wp_TrimPrefix
    try wp_auto
    have he : targetEndpoint t = strings.trimPrefix t.URL'.Opaque' go!"/" := by
      unfold targetEndpoint; rw [ite_eq_left Hif]
    rw [he]
    iapply HΦ; itrivial
  · wp_apply wp_TrimPrefix
    try wp_auto
    have he : targetEndpoint t = strings.trimPrefix t.URL'.Path' go!"/" := by
      unfold targetEndpoint; rw [ite_eq_right Hif]
    rw [he]
    iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial

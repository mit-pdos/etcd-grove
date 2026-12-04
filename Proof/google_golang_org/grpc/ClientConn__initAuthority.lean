/-
The proof of `(*ClientConn).initAuthority` (`Spec/google_golang_org/grpc/ClientConn__initAuthority.lean`).
-/
module

public import Spec.google_golang_org.grpc.ClientConn__initAuthority
public import Spec.google_golang_org.grpc.encodeAuthority
public import Spec.google_golang_org.grpc.resolver.Target__Endpoint
public import Perennial.Spec.strings.HasPrefix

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

theorem grpc.ClientConn.initAuthority.wp_proof
    (wp_Endpoint : resolver.Target.Endpoint.spec (GF := GF) (hG := hG))
    (wp_HasPrefix : _root_.Perennial.strings.HasPrefix.spec (GF := GF) (hG := hG))
    (wp_encodeAuthority : grpc.encodeAuthority.spec (GF := GF) (hG := hG)) :
    grpc.ClientConn.initAuthority.spec (GF := GF) (hG := hG) := by
  intro cc d dq pt pq rb rq ii au0
  wp_start as ⟨Hd, Hpt, Hrb, Hau, %Hp⟩
  obtain ⟨hau, ⟨v, hvp, htc⟩, hrb, hts⟩ := Hp
  ihave #Hres : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.resolver $$ []
  · iPkgInit
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  wp_auto
  rw [htc]
  wp_auto
  wp_method_call
  unfold google_golang_org.grpc.credentials.insecure.insecureTC.Info.impl
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_Endpoint
  rw [hau]
  wp_auto
  subst hrb
  simp only [hts, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  wp_apply wp_HasPrefix
  wp_if_destruct
  all_goals (
    (try wp_auto)
    wp_apply wp_encodeAuthority as %r -
    (try wp_auto)
    iapply HΦ
    iframe
    ipureintro; rfl)

end proof

end EtcdGrove
end Perennial

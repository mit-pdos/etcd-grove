/-
Proof of `Spec/go_etcd_io/etcd/client/v3/routingClientConn__Invoke.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.routingClientConn__Invoke
public import Spec.go_etcd_io.etcd.client.v3.Client__connectionForContext

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem routingClientConn.Invoke.wp_proof
    (wp_cfc : Client.connectionForContext.spec (GF := GF) (hG := hG)) :
    routingClientConn.Invoke.spec (GF := GF) (hG := hG) := by
  intro r conn ctx method args reply opts Q
  wp_start as ⟨Htok, #Hr, #Hn, Hk⟩
  iunfold routingAt at Hr
  icases Hr with ⟨%cl, #Hcl, #Hro, -⟩
  wp_auto
  wp_apply wp_cfc cl conn ctx $$ [$Hpkg $Htok $Hro $Hn] as %cc %err ⟨Htok, Hres⟩
  icases Hres with (%Hok | ⟨%Hcc, #Herr⟩)
  · obtain ⟨rfl, rfl⟩ := Hok
    wp_auto
    icases Hk with ⟨Hk, -⟩
    wp_bind (App (App (App (App (App
      (Val (cc @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!! go!"Invoke"))
      (Val #(GoInterface.ok ctx))) (Val #method)) (Val #args)) (Val #reply)) (Val #opts))
    ihave Hk' := Hk $$ Htok
    iunfold grpcInvokeWP at Hk'
    iapply wp_wand_r
    isplitl [Hk']
    · iexact Hk'
    iintro %v ⟨%e, %Hv, HQ⟩
    subst Hv
    wp_auto
    iapply HΦ
    iexact HQ
  · subst Hcc
    ihave #Herr' := Herr
    iunfold poolClosedErr at Herr'
    icases Herr' with ⟨%Hne, -⟩
    cases err with
    | nil => exact absurd rfl Hne.1
    | ok ei =>
      wp_auto
      icases Hk with ⟨-, Hk⟩
      iapply HΦ
      iapply Hk $$ Htok %_ Herr

end proof

end EtcdGrove
end Perennial

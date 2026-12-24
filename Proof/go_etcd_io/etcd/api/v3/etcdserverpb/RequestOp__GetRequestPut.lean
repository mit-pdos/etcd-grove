/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RequestOp__GetRequestPut.lean`. Lean-first
(no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__GetRequestPut

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

theorem RequestOp.GetRequestPut.wp_proof : RequestOp.GetRequestPut.spec (GF := GF) (hG := hG) := by
  intro p op
  wp_start as #Hp
  cases op
  case txn cs ts es =>
    iunfold txn.requestOpIsW at Hp
    icases Hp with ⟨%Hnn, %w, %r, #Hreq, -⟩
    wp_auto
    wp_if_destruct
    · exact absurd rfl Hnn
    · iapply HΦ; ipureintro; rfl
  case put o =>
    iunfold txn.requestOpIsW at Hp
    icases Hp with ⟨%Hnn, %w, %r, #Hreq, #Hw, #Hr⟩
    wp_auto
    wp_if_destruct
    · exact absurd rfl Hnn
    · try wp_auto
      iapply HΦ; iexact Hr
  all_goals
    iunfold txn.requestOpIsW at Hp
    icases Hp with ⟨%Hnn, %w, %r, #Hreq, -⟩
    wp_auto
    wp_if_destruct
    · exact absurd rfl Hnn
    · try wp_auto
      iapply HΦ; ipureintro; rfl

theorem RequestOp.GetRequestPut.wp_proofFrozen :
    RequestOp.GetRequestPut.specFrozen (GF := GF) (hG := hG) := by
  intro p c
  wp_start as #Hp
  rcases c with ⟨o, uf⟩
  iunfold EtcdPb.reqOpRoC at Hp
  icases Hp with ⟨%Hnn, ⟨%iv, #Hreq, #HU⟩, -, -⟩
  rcases o with _ | (r | r | r | t)
  · iunfold EtcdPb.reqOpURo at HU
    icases HU with %Hiv
    subst Hiv
    wp_auto
    wp_if_destruct
    · exact absurd rfl Hnn
    · try wp_auto
      iapply HΦ; ipureintro; rfl
  case some.put =>
    iunfold EtcdPb.reqOpURo at HU
    icases HU with ⟨%w, %q, %Hiv, #Hw, #Hr⟩
    obtain ⟨rfl, -⟩ := Hiv
    wp_auto
    wp_if_destruct
    · exact absurd rfl Hnn
    · try wp_auto
      iapply HΦ; iexact Hr
  all_goals
    iunfold EtcdPb.reqOpURo at HU
    icases HU with ⟨%w, %q, %Hiv, -⟩
    obtain ⟨rfl, -⟩ := Hiv
    wp_auto
    wp_if_destruct
    · exact absurd rfl Hnn
    · try wp_auto
      iapply HΦ; ipureintro; rfl

theorem RequestOp.GetRequestPut.wp_proofField :
    RequestOp.GetRequestPut.specField (GF := GF) (hG := hG) := by
  intro p w rr
  wp_start as ⟨%Hnn, #Hr, #Hrr⟩
  wp_auto
  wp_if_destruct
  · exact absurd rfl Hnn
  · wp_end

end proof

end EtcdGrove
end Perennial

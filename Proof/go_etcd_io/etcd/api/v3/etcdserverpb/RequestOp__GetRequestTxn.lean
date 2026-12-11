/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RequestOp__GetRequestTxn.lean`. Lean-first
(no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RequestOp__GetRequestTxn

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

theorem RequestOp.GetRequestTxn.wp_proof : RequestOp.GetRequestTxn.spec (GF := GF) (hG := hG) := by
  intro p op
  wp_start as #Hp
  cases op
  case txn cs ts es =>
    ihave #⟨%Hnn, %w, %r, #Hreq, #Hrt, #Hf⟩ := txn.requestOpIsW_txn p cs ts es $$ Hp
    wp_auto
    wp_if_destruct
    · exact absurd rfl Hnn
    · try wp_auto
      iapply HΦ
      iexact Hf
  all_goals
    iunfold txn.requestOpIsW at Hp
    icases Hp with ⟨%Hnn, %w, %r, #Hreq, -⟩
    wp_auto
    wp_if_destruct
    · exact absurd rfl Hnn
    · try wp_auto
      iapply HΦ; ipureintro; rfl

end proof

end EtcdGrove
end Perennial

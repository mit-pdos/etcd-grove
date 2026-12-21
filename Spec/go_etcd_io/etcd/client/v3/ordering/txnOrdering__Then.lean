/-
`(*txnOrdering).Then(ops...)` (`client/v3/ordering/kv.go`; #101 item 8, 2026-12-21). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.ordering.Obj

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 client ordering

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.ordering.Assumptions]

/-- `txn.Then(ops...)` under `mu`: records `ops` and forwards them to the inner builder's `Then`. -/
abbrev txnOrdering.Then.spec : Prop :=
  ∀ (tp kv : Loc) (t v : GoInterfaceOk) (p : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool)
    (R : Int → IProp GF) (V : IProp GF) (B' : TxnBuild → IProp GF) (b : TxnBuild)
    (sl : GoSlice) (ts : List OpT) (ops : List TxnOp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.ordering ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      txnOrdB tp kv t v p γ wl dup R V B' b ∗ opsTAt sl ts ∗
      ⌜OpT.txnOps ts = some ops ∧ b.cthen = false ∧ b.celse = false ∧ OpT.pfxSizeOkL p ts⌝ }}
    (App (Val (tp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.ordering.txnOrdering.ty @!! go!"Then")) (Val #sl))
  {{ RET #(GoInterface.ok ⟨go.GoType.PointerType go_etcd_io.etcd.client.v3.ordering.txnOrdering.ty, #tp⟩);
      txnOrdB tp kv t v p γ wl dup R V B'
        { b with model := { b.model with thenOps := b.model.thenOps ++ ops }, cthen := true } }}

end spec

end EtcdGrove
end Perennial

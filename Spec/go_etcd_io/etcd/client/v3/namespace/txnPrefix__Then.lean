/-
`(*txnPrefix).Then(ops...)` (`client/v3/namespace/kv.go`, #100). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.namespace.TxnPfx

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.«namespace».Assumptions]

/-- `txn.Then(ops...)` of a `*txnPrefix` over the inner view's builder `t` (at `p`, state `B'`): the operations
prefixed by the `*kvPrefix`'s `q` (prefixOps), then the inner builder's `Then`, whose result is stored back; the builder
returned. The view's premise at `p ++ q` gives the inner view's at `p` and prefixOps's. -/
abbrev txnPrefix.Then.spec : Prop :=
  ∀ (tp kv : Loc) (t : GoInterfaceOk) (p q : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool)
    (B' : TxnBuild → IProp GF) (b : TxnBuild) (sl : GoSlice) (ts : List OpT) (ops : List TxnOp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      structFieldRef go_etcd_io.etcd.client.v3.«namespace».kvPrefix go!"pfx" kv ↦□ q ∗
      txnViewSpec t p γ wl dup B' ∗ txnPfxB tp t kv q B' b ∗ opsTAt sl ts ∗
      ⌜nsPfxOk q ∧ OpT.txnOps ts = some ops ∧ b.cthen = false ∧ b.celse = false ∧ OpT.pfxSizeOkL (p ++ q) ts⌝ }}
    (App (Val (tp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.«namespace».txnPrefix.ty @!!
      go!"Then")) (Val #sl))
  {{ RET #(GoInterface.ok ⟨go.GoType.PointerType go_etcd_io.etcd.client.v3.«namespace».txnPrefix.ty, #tp⟩);
      txnPfxB tp t kv q B' { b with model := { b.model with thenOps := b.model.thenOps ++ ops }, cthen := true } }}

end spec

end EtcdGrove
end Perennial

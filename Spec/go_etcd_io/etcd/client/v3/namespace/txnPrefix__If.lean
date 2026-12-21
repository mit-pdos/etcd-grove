/-
`(*txnPrefix).If(cs...)` (`client/v3/namespace/kv.go`, #100). Lean-first (no Rocq counterpart).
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

/-- `txn.If(cs...)` of a `*txnPrefix` over the inner view's builder `t` (at `p`, state `B'`): the comparisons
prefixed by the `*kvPrefix`'s `q` (prefixCmps), then the inner builder's `If`, whose result is stored back; the builder
returned. The view's premise at `p ++ q` gives the inner view's at `p` and prefixCmps's. -/
abbrev txnPrefix.If.spec : Prop :=
  ∀ (tp kv : Loc) (t : GoInterfaceOk) (p q : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool)
    (B' : TxnBuild → IProp GF) (b : TxnBuild) (sl : GoSlice) (ms : List CmpModel),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      structFieldRef go_etcd_io.etcd.client.v3.«namespace».kvPrefix go!"pfx" kv ↦□ q ∗
      txnViewSpec t p γ wl dup B' ∗ txnPfxB tp t kv q B' b ∗ cmpsAt sl ms ∗
      ⌜nsPfxOk q ∧ b.cif = false ∧ b.cthen = false ∧ b.celse = false ∧ ∀ m ∈ ms, cmpSizeOk (m.pfx (p ++ q))⌝ }}
    (App (Val (tp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.«namespace».txnPrefix.ty @!!
      go!"If")) (Val #sl))
  {{ RET #(GoInterface.ok ⟨go.GoType.PointerType go_etcd_io.etcd.client.v3.«namespace».txnPrefix.ty, #tp⟩);
      txnPfxB tp t kv q B' { b with model := { b.model with cmps := b.model.cmps ++ ms }, cif := true } }}

end spec

end EtcdGrove
end Perennial

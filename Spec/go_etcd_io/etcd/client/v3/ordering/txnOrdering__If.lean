/-
`(*txnOrdering).If(cs...)` (`client/v3/ordering/kv.go`; #101 item 8, 2026-12-21). Lean-first (no Rocq counterpart).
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

/-- `txn.If(cs...)` under `mu`: records `cs` (replacing the empty comparisons of a build without `If`) and forwards them
to the inner builder's `If` (`txnViewSpec`); the builder returned. -/
abbrev txnOrdering.If.spec : Prop :=
  ∀ (tp kv : Loc) (t v : GoInterfaceOk) (p : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool)
    (R : Int → IProp GF) (V : IProp GF) (B' : TxnBuild → IProp GF) (b : TxnBuild)
    (sl : GoSlice) (ms : List CmpModel),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.ordering ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      txnOrdB tp kv t v p γ wl dup R V B' b ∗ cmpsAt sl ms ∗
      ⌜b.cif = false ∧ b.cthen = false ∧ b.celse = false ∧ ∀ m ∈ ms, cmpSizeOk (m.pfx p)⌝ }}
    (App (Val (tp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.ordering.txnOrdering.ty @!! go!"If")) (Val #sl))
  {{ RET #(GoInterface.ok ⟨go.GoType.PointerType go_etcd_io.etcd.client.v3.ordering.txnOrdering.ty, #tp⟩);
      txnOrdB tp kv t v p γ wl dup R V B' { b with model := { b.model with cmps := b.model.cmps ++ ms }, cif := true } }}

end spec

end EtcdGrove
end Perennial

/-
`(*txnOrdering).Commit()` (`client/v3/ordering/kv.go`; #101 item 8, 2026-12-21). Lean-first (no Rocq counterpart).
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

/-- `txn.Commit()`: `getPrevRev` (with the caller's `levelTok 0`), then `OpTxn` of the recorded parts (the build's
model) through the inner `Do`, its update given the floor `prev` read and checked at the answer's revision (`ordQ`,
`txnRevOf`); an answer at or above `prevRev` is recorded (`setPrevRev`) and returned, one below it calls the
violation function, whose error is returned (`txnOrdSpec`'s `Commit`). -/
abbrev txnOrdering.Commit.spec : Prop :=
  ∀ (tp kv : Loc) (t v : GoInterfaceOk) (p : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool)
    (R : Int → IProp GF) (V : IProp GF) (B' : TxnBuild → IProp GF) (b : TxnBuild)
    (Q : KVState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.ordering ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      levelTok 0 ∗ txnOrdB tp kv t v p γ wl dup R V B' b ∗
      (∀ prev : Int, □ R prev -∗ commitPreV γ wl dup (txnWireOf (b.model.pfx p))
        (ordQ R V prev (txnRevOf (txnWireOf (b.model.pfx p))) Q)) }}
    (App (Val (tp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.ordering.txnOrdering.ty @!! go!"Commit")) (Val #()))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      (txnOutV γ dup p b.model Q resp err ∨ (⌜err ≠ GoInterface.nil ∧ resp = null⌝ ∗ □ V)) }}

end spec

end EtcdGrove
end Perennial

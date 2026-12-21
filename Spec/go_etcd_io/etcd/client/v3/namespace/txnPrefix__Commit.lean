/-
`(*txnPrefix).Commit()` (`client/v3/namespace/kv.go`, #100). Lean-first (no Rocq counterpart).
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

/-- `txn.Commit()` of a `*txnPrefix` over the inner view's builder `t` (at `p`, state `B'`): the inner builder's
`Commit`, then on success the reply's keys stripped of the `*kvPrefix`'s `q` (`unprefixTxnResponse`): the view's
`Commit` at `p ++ q` (`txnViewSpec`'s), for a prefix `prefixInterval` handles (`nsPfxOk q`). -/
abbrev txnPrefix.Commit.spec : Prop :=
  ∀ (tp kv : Loc) (t : GoInterfaceOk) (p q : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool)
    (B' : TxnBuild → IProp GF) (b : TxnBuild) (Q : KVState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.«namespace» ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      structFieldRef go_etcd_io.etcd.client.v3.«namespace».kvPrefix go!"pfx" kv ↦□ q ∗
      txnViewSpec t p γ wl dup B' ∗ levelTok 0 ∗ txnPfxB tp t kv q B' b ∗
      commitPreV γ wl dup (txnWireOf (b.model.pfx (p ++ q))) Q ∗ ⌜nsPfxOk q⌝ }}
    (App (Val (tp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.«namespace».txnPrefix.ty @!!
      go!"Commit")) (Val #()))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      txnOutV γ dup (p ++ q) b.model Q resp err }}

end spec

end EtcdGrove
end Perennial

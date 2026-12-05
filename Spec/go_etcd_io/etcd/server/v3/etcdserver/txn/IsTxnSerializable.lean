/-
`IsTxnSerializable` (`txn.go`). Lean-first; see `TxnRun.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.InvTxn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.txn
  go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.storage.mvcc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.txn.Assumptions]

/-- `IsTxnSerializable(r)`: the transaction has an operation and every operation of both branches
is a serializable range (`txnServedLocally`: `txnSerializable`, the client's "not linearizable"
(`serializable_linearizable`), but false for a transaction without operations, which the fork's
`35bf587b6` serves through the read index, `issues/etcd-txn-empty-serializable.md`). -/
abbrev txn.IsTxnSerializable.spec : Prop :=
  ∀ (rt : Loc) (t : TxnModel),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn ∗ txn.txnRequestIs rt t }}
    (App (Val (@! txn.IsTxnSerializable)) (Val #rt))
  {{ RET #(txn.txnServedLocally t); True }}

end spec

end EtcdGrove
end Perennial

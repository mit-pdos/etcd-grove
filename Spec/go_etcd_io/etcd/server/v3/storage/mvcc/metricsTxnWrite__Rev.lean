/-
`metricsTxnWrite.Rev` (`metrics_txn.go`: promoted from the wrapped `TxnWrite`: a read
transaction's `txnReadWrite` around a `storeTxnRead`, down to `storeTxnCommon.Rev`, or a write
transaction's `storeTxnWrite.Rev`). Lean-first
(no Rocq counterpart); see `InvStore.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.TxnRange
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.TxnSteps
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.TxnBare

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- `mw.Rev()` of a transaction of either kind: the revision it began at (`TxnKind.beginRev`: a
read transaction's revision, a write transaction's committed log's last). -/
abbrev mvcc.metricsTxnWrite.Rev.spec : Prop :=
  ∀ (trace : Loc) (mw s : Loc) (γ : mvcc.StoreNames) (kind : mvcc.TxnKind) (crev : Int)
    (Z Tr : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.isTxnT mw s γ trace kind crev Z Tr }}
    (App (Val (mw @!! go.GoType.PointerType metricsTxnWrite.ty @!! go!"Rev")) (Val #()))
  {{ RET #(kind.beginRev : w64); mvcc.isTxnT mw s γ trace kind crev Z Tr }}

/-- **`Rev()` of a lock-only read transaction** (M6b-1, 2026-12-10; `TxnBare.lean`): its revision. -/
abbrev mvcc.metricsTxnWrite.Rev.specBare : Prop :=
  ∀ (trace : Loc) (mw s : Loc) (γ : mvcc.StoreNames) (log : mvcc.Log) (rev : w64) (crev : Int),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.isTxnBare mw s γ trace log rev crev }}
    (App (Val (mw @!! go.GoType.PointerType metricsTxnWrite.ty @!! go!"Rev")) (Val #()))
  {{ RET #rev; mvcc.isTxnBare mw s γ trace log rev crev }}

end spec

end EtcdGrove
end Perennial

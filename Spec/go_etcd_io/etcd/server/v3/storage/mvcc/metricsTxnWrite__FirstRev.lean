/-
`metricsTxnWrite.FirstRev` (`metrics_txn.go`: promoted from the wrapped `TxnWrite`, here a read
transaction's `txnReadWrite` around a `storeTxnRead`, down to `storeTxnCommon.FirstRev`). Lean-first
(no Rocq counterpart); see `InvStore.lean`.
-/
module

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

/-- `mw.FirstRev()` of a read transaction: the compaction revision `crev` it observed (`store.Read`
sets `firstRev` from `s.compactMainRev`; 2026-10-13, unit 6a: `-1` of the frozen transaction, the
instance at `isTxnRead`'s defaults). -/
abbrev mvcc.metricsTxnWrite.FirstRev.spec : Prop :=
  ∀ (trace : Loc) (mw s : Loc) (γ : mvcc.StoreNames) (log : mvcc.Log) (rev : w64) (crev : Int)
    (Z Tr : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.isTxnReadT mw s γ trace log rev crev Z Tr }}
    (App (Val (mw @!! go.GoType.PointerType metricsTxnWrite.ty @!! go!"FirstRev")) (Val #()))
  {{ RET #(W64 crev : w64); mvcc.isTxnReadT mw s γ trace log rev crev Z Tr }}

/-- **`FirstRev()` of a lock-only read transaction** (M6b-1, 2026-12-10; `TxnBare.lean`): its
compaction revision. -/
abbrev mvcc.metricsTxnWrite.FirstRev.specBare : Prop :=
  ∀ (trace : Loc) (mw s : Loc) (γ : mvcc.StoreNames) (log : mvcc.Log) (rev : w64) (crev : Int),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.isTxnBare mw s γ trace log rev crev }}
    (App (Val (mw @!! go.GoType.PointerType metricsTxnWrite.ty @!! go!"FirstRev")) (Val #()))
  {{ RET #(W64 crev : w64); mvcc.isTxnBare mw s γ trace log rev crev }}

end spec

end EtcdGrove
end Perennial

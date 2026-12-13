/-
`metricsTxnWrite.End` (metrics_txn.go). Lean-first (no Rocq counterpart); see `InvStore.lean`.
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

/-- `tw.End()` of a transaction (a read or a write one, `TxnKind`; a write one without its
key-values, `isTxnEnd`: `isTxn_toEnd`): the metrics updated, the wrapped transaction ended
(`storeTxnRead.End` or `storeTxnWrite.End`): the tokens are back, and a write transaction's
committed log is certified (`txnEndPost`). A write transaction's `Unlock` takes the batch
lock's invariant back (`txnEndPre`). At any compaction revision `crev`, the tokens back as
`storeReaderC` with the reader's tag `Z` (2026-10-13, unit 6a); the readers' statement
(`storeReader`) is `specR` (`spec_R`, `ReaderSpecs.lean`). (M4, track B, 2026-11-06;
`Api/TxnSteps.lean`) A write transaction's slot is any `Y` (`isTxnEndY`), and the API's ghost state
moves by the caller's step, with the frozen state excluded by the caller's `G` (`txnEndX`, given
back with the step's result, `txnEndXPost`: `storeTxnWrite.End`'s). (M4, track B, 2026-11-06, the two
internal changes) The transaction's trace part is any `Tr` (`isTxnEndY`'s, given back: the API's
transaction holds none), and a write transaction's `Unlock` takes the batch lock's invariant by the
store's name of it alone (`txnEndPreH`: `hookP`), with no writer's fragment back (`txnEndPostH`). ((S), 2026-12-08) The caller's update takes the step's
result `R` (`txnEndPreH γ kind R Zu`), which is not given back. -/
abbrev mvcc.metricsTxnWrite.End.spec : Prop :=
  ∀ (trace : Loc) (mw s : Loc) (γ : mvcc.StoreNames) (kind : mvcc.TxnKind) (crev : Int)
    (Z Y G R Tr Zu : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.isTxnEndY mw s γ trace kind crev Z Y Tr ∗
      mvcc.txnEndPreH γ kind R Zu ∗ mvcc.txnEndX γ kind crev Y G R }}
    (App (Val (mw @!! go.GoType.PointerType metricsTxnWrite.ty @!! go!"End")) (Val #()))
  {{ RET #(); mvcc.storeReaderC s γ ∗ □ Z ∗ mvcc.txnEndPostH γ kind ∗
      Tr ∗ mvcc.txnEndXPost kind G Zu }}

/-- **`End()` of a lock-only read transaction** (M6b-1, 2026-12-10; `TxnBare.lean`): the slots of the
store's two locks (`revSlot`) and the level-`0` token back. -/
abbrev mvcc.metricsTxnWrite.End.specBare : Prop :=
  ∀ (trace : Loc) (mw s : Loc) (γ : mvcc.StoreNames) (log : mvcc.Log) (rev : w64) (crev : Int),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.isTxnBare mw s γ trace log rev crev }}
    (App (Val (mw @!! go.GoType.PointerType metricsTxnWrite.ty @!! go!"End")) (Val #()))
  {{ RET #(); mvcc.revSlot s γ ∗ levelTok 0 }}

end spec

end EtcdGrove
end Perennial

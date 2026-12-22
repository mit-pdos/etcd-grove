/-
`storeTxnWrite.Range` (kvstore_txn.go). Lean-first (no Rocq counterpart); see `InvStore.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ReqCtx
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.TxnRange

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

/-- `tw.Range(ctx, key, end, ro)`: the write transaction's range read sees its own pending
changes. It is `rangeKeys` at the transaction's revision (`writeRev`: the pending one once it
has a change, else the committed log's last) of the committed log with the pending revision
appended (`ilog ++ [pend]`; with no change the empty revision changes nothing), read from the
index by the writer and from the bucket through the batch transaction, which sees its own
puts. At `context.TODO()` (`todo`), no context error. At the compaction revision `crev` the
transaction observed: `ErrCompacted` below it, the uncompacted outcome at or above it
(`rangeOutcomeC`; 2026-10-13, unit 6a). The readers' statement is `specR` (`spec_R`, `ReaderSpecs.lean`). -/
abbrev mvcc.storeTxnWrite.Range.spec : Prop :=
  ∀ (trace : Loc) (tw s : Loc) (γ : mvcc.StoreNames) (ilog : mvcc.Log) (pend : List mvcc.Change)
    (κ : mvcc.CtxErrK GF) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (todo : Bool)
    (key endk : GoSlice) (k e : GoString) (ro : RangeOptions) (te : Bool) (crev : Int) (Z : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.storeTxnWriteIs tw s γ trace ilog pend crev Z ∗ mvcc.reqCtx κ todo ctx cd ∗ κ.tok ∗ key ↦*□ k ∗
      endk ↦*□ e ∗ traceutil.ownTrace trace te }}
    (App (App (App (App (Val (tw @!! go.GoType.PointerType storeTxnWrite.ty @!! go!"Range"))
      (Val #(GoInterface.ok ctx))) (Val #key)) (Val #endk)) (Val #ro))
  {{ (r : Loc) (err : GoInterface), RET (PairV #r #err);
      ⌜todo = true → r ≠ null⌝ ∗ κ.tok ∗
      mvcc.storeTxnWriteIs tw s γ trace ilog pend crev Z ∗ traceutil.ownTrace trace te ∗
      mvcc.rangeOutcomeC r err (ilog ++ [pend]) (W64 ((mvcc.writeRev ilog pend : Nat) : Int)) crev
        (decide (endk = slice.nil)) k e ro κ.errIs }}

end spec

end EtcdGrove
end Perennial

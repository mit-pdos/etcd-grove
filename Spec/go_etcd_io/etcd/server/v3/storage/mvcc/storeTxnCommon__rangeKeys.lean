/-
`storeTxnCommon__rangeKeys` (`kvstore_txn.go`). Lean-first (no Rocq counterpart); see `InvStore.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ReqCtx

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

/-- `txc.rangeKeys(ctx, key, end, curRev, ro)` of a transaction at revision `curRev` of the log
`log` answers `rangeOutcome`: the index's answers at that revision, with the key-values the
bucket holds for them. What it uses of the `storeTxnCommon` at `txc`: its fields `s`, `tx` and
`trace` (at any fraction, given back); of its reader `tx`: a reader of a bucket `m` holding
`log`'s, but for keys compaction may have deleted (`keyReaderD … (delKey γ)`: a thinned snapshot,
or the batch transaction), with the reader's own resource `R` (given back); of the index: what the
transaction knows of it (`idxKnows`: a committed log's certificate for a read transaction,
the writer's handle for a write transaction, with its pending revision; given back), and
`curRev` a revision of `log`. The context is a request context (`mvcc.reqCtx κ todo`, `ReqCtx.lean`;
#101 item 7, 2026-12-21, ledger "stream context (6)": until then `rangeCtx todo`, an `isContext` or
`context.TODO()`'s, now `ctxK`'s instance, `mvcc.reqCtx_of_rangeCtx`): its `Done()` is selected on and,
once closed, its `Err()` called, lent `κ.tok` (given back), whose error the result wraps (`rangeOutcomeC`
at `κ.errIs`); at `todo` the context is never done and the result is not `nil` (no context error).
The compaction revision `c` (`compactMainRev`, read under `s.mu`, which the transaction holds
shared: part of its points-to and of the revision's authority, given back) makes a read below
it `ErrCompacted` (`rangeOutcomeC`; 2026-10-13, compaction's unit 5a). A read at or above it
names no key compaction deleted (`rangeAnswers_not_del`), given a certified log `lc` that `log`
extends with `c` among its revisions (the read transaction's own log; the write transaction's
committed one): the deleted keys' logs agree with `log` up to their compaction revisions
(2026-10-13, unit 6a). -/
abbrev mvcc.storeTxnCommon.rangeKeys.spec : Prop :=
  ∀ (txc s trace ti : Loc) (rt : GoInterfaceOk) (dq : DFrac) (m : mvcc.Bucket) (R : IProp GF)
    (γ : mvcc.StoreNames) (kn : mvcc.IdxKnow) (log : mvcc.Log) (rev : w64)
    (κ : mvcc.CtxErrK GF) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (todo : Bool)
    (key endk : GoSlice) (k e : GoString) (ro : RangeOptions) (qm qc : Qp) (c : Int) (lc : mvcc.Log)
    (te : Bool) (dqi : DFrac),
  trace ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.isStore s γ ∗
      txc.[storeTxnCommon, go!"s"] ↦{dq} s ∗
      txc.[storeTxnCommon, go!"tx"] ↦{dq} (GoInterface.ok rt : GoInterface) ∗
      txc.[storeTxnCommon, go!"trace"] ↦{dq} trace ∗
      mvcc.keyReaderD rt m R (mvcc.delKey γ) ∗ R ∗ ⌜GMap.Subseteq (mvcc.bucketMap log) m⌝ ∗
      mvcc.idxCert γ.idx lc ∗ ⌜lc <+: log ∧ c < lc.length⌝ ∗
      mvcc.idxKnows γ.idx kn ∗ ⌜kn.log = log⌝ ∗ ⌜log ≠ []⌝ ∗
      ⌜0 ≤ sint.Z rev ∧ sint.Z rev < log.length⌝ ∗
      mvcc.isTreeIndex ti γ.idx ∗ s.[store, go!"kvindex"] ↦{dqi} (interface.mkOk (go.GoType.PointerType treeIndex.ty) #ti : GoInterface) ∗
      mvcc.idxReader ti γ.idx ∗ mvcc.reqCtx κ todo ctx cd ∗ κ.tok ∗ key ↦*□ k ∗ endk ↦*□ e ∗
      s.[store, go!"compactMainRev"] ↦{DFrac.own qm} (W64 c : w64) ∗ mvcc.crevUB γ.idx qc c ∗
      ⌜-1 ≤ c ∧ c < 2 ^ 63⌝ ∗ traceutil.ownTrace trace te }}
    (App (App (App (App (App (Val (txc @!! go.GoType.PointerType storeTxnCommon.ty @!!
      go!"rangeKeys")) (Val #(GoInterface.ok ctx))) (Val #key)) (Val #endk)) (Val #rev)) (Val #ro))
  {{ (r : Loc) (err : GoInterface), RET (PairV #r #err);
      ⌜todo = true → r ≠ null⌝ ∗
      txc.[storeTxnCommon, go!"s"] ↦{dq} s ∗
      txc.[storeTxnCommon, go!"tx"] ↦{dq} (GoInterface.ok rt : GoInterface) ∗
      txc.[storeTxnCommon, go!"trace"] ↦{dq} trace ∗
      R ∗ mvcc.idxKnows γ.idx kn ∗ mvcc.idxReader ti γ.idx ∗
      s.[store, go!"kvindex"] ↦{dqi} (interface.mkOk (go.GoType.PointerType treeIndex.ty) #ti : GoInterface) ∗
      s.[store, go!"compactMainRev"] ↦{DFrac.own qm} (W64 c : w64) ∗ mvcc.crevUB γ.idx qc c ∗
      traceutil.ownTrace trace te ∗ κ.tok ∗
      mvcc.rangeOutcomeC r err log rev c (decide (endk = slice.nil)) k e ro κ.errIs }}

end spec

end EtcdGrove
end Perennial

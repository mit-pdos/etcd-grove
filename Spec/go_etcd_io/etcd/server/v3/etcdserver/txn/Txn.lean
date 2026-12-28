/-
`Txn` (`txn.go`). Lean-first; see `TxnRun.lean`, `InvTxn.lean`, `SoleWriter.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.ApiVocab
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.InvWarn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.TxnReplyRt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.TxnPartRt

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.txn
  go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.storage.mvcc
open mvcc.api (MvccState MTxn MvccReachable MvccName MvccStorage mvccN mvccLeases)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.txn.Assumptions]

local notation "pkgInit" => isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.txn

/-- **`Txn(...)` at the sole writer of `log`** (the apply thread), at a context never canceled:
the read transaction at the caller's read update, whose commit the caller gives with the pin
(`σ.log = log`) and `Qr σ`; for a request that writes, once the checks passed, txn turns `Qr σ`
into the write updates by the caller's wand, told that the checks passed (the paths find their
previous key-values, `PathsIgnOk`, and name live leases of `L`, `PathsLeaseOk`) (`txnBeginAU`: the begin, with the pin again, then the commit
of the run's changes). Either one of `checkTxn`'s errors (no response, no trace, nothing
written, `Pre`, `Qr σ` back), or the
server's transaction at `log` (`srvRunTxn`), its response with header revision `writeRev log chs`,
the leases still known; a write request's under the batch lock (the hook's `Q` given to the commit,
`txnBeginAUW`: (S), 2026-12-08) and committed by the caller's updates (`Qw σ`), a read-only one on the read transaction (`Pre`). No size premise: every
sort's from `Txn.Range`'s `stateOk`, at the read transaction or at the write transaction's pending
state. The logger nil or a zap logger (`EnsureTrace`'s; premise fixes 6).

(Strict M1, 2026-11-05: restated over mvcc's API as `notes/mvcc-api-clients/TxnSpecs.lean`
drafts it, frozen; `notes/mvcc-api-clients/clients-txn.md`. The wand's `PathsIgnOk`: decided by
the coordinator, 2026-11-06, `clients-txn.md` §8; its `PathsLeaseOk`: auth-lease S3a2, approved by etcd-grove-81,
2026-11-15, ledger 2026-11-15 "txn.Txn's write wand is not told the lease check". Auth-lease S4 item 7b,
2026-11-17: in the lessor window `w`, each operation of the run within it, `WinOps`, the caller's at the begin:
`txnBeginAUW`.) -/
abbrev txn.Txn.specSole : Prop :=
  ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (lg rt : Loc) (shared : Bool)
    (kv le : GoInterface) (skip : Bool) (γ : MvccName) (log : mvcc.Log) (t : TxnModel) (q : Qp)
    (B : MvccStorage) (P Pre Q : IProp GF) (f : GoFunc) (L : List w64) (ot : Option Loc) (te : Bool)
    (Qr Qw : MvccState → IProp GF) (w : Option lease.LWin),
  {{ pkgInit ∗ mvcc.api.isMvcc kv γ ∗ mvcc.api.mvccReaders γ 1 ∗
      txn.kvBackend γ q B P f ∗
      txn.isTxnLessor le (mvccLeases γ) ∗ txn.txnRequestIs rt t ∗ mvcc.txnCtx ctx cd ∗
      traceutil.ctxTraceIs ctx ot ∗ traceutil.ownTraceOpt ot te ∗ mvcc.neverDone cd ∗ zapLoggerOrNil lg ∗
      txn.leasesKnown L (mvcc.stateAfter log) ∗
      lease.lessorUserW (mvccLeases γ) L (mvcc.leaseItemsOf (mvcc.stateAfter log)) w ∗
      ⌜txn.TxnPreA log t ∧ t.putsLe etcdKeyMax⌝ ∗
      txn.csA P f Pre Q (mvcc.api.storageBL B) ∗
      txn.readAU γ (fun σ => iprop(⌜σ.log = log⌝ ∗ Qr σ)) ∗
      (if txn.txnReadonly t then iprop(True)
       else iprop(∀ σ : MvccState,
         ⌜txn.PathsIgnOk (mvcc.stateAfter log) (t.branch (txn.txnOk (mvcc.stateAfter log) t)) ∧
           txn.PathsLeaseOk (mvcc.stateAfter log) L (t.branch (txn.txnOk (mvcc.stateAfter log) t))⌝ -∗
         Qr σ -∗ txn.txnBeginAUW γ w log t P Q Qw)) }}
    (App (App (App (App (App (App (App (Val (@! txn.Txn)) (Val #(GoInterface.ok ctx))) (Val #lg))
      (Val #rt)) (Val #shared)) (Val #kv)) (Val #le)) (Val #skip))
  {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
      mvcc.api.mvccReaders γ 1 ∗ txn.kvBackend γ q B P f ∗
      ∃ σr : MvccState, ⌜σr.log = log ∧ txn.Reach σr⌝ ∗
      ((⌜resp = null ∧ trace = null ∧ err ≠ GoInterface.nil ∧
            (txn.txnLeased t → ¬ (txn.PathsIgnOk (mvcc.stateAfter log)
              (t.branch (txn.txnOk (mvcc.stateAfter log) t)) ∧ txn.PathsLeaseOk (mvcc.stateAfter log)
              L (t.branch (txn.txnOk (mvcc.stateAfter log) t))))⌝ ∗ txn.checkErrIs err ∗
          (txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrKeyNotFound err -∗
            ⌜¬ txn.PathsIgnOk (mvcc.stateAfter log) (t.branch (txn.txnOk (mvcc.stateAfter log) t))⌝) ∗
          Pre ∗ Qr σr ∗
          lease.lessorUserW (mvccLeases γ) L (mvcc.leaseItemsOf (mvcc.stateAfter log)) w ∗
          (∃ (t' : Loc) (te' : Bool), traceutil.ownTrace t' te' ∗
            ⌜∀ t0, ot = some t0 → te = false → t' = t0⌝)) ∨
       (⌜err = GoInterface.nil ∧ trace ≠ null ∧
          (txn.txnReadonly t = true → txn.txnChs log t = []) ∧
          txn.PathsIgnOk (mvcc.stateAfter log) (t.branch (txn.txnOk (mvcc.stateAfter log) t)) ∧
          txn.PathsLeaseOk (mvcc.stateAfter log) L (t.branch (txn.txnOk (mvcc.stateAfter log) t))⌝ ∗
        (∃ te' : Bool, traceutil.ownTrace trace te') ∗ ⌜∀ t0, ot = some t0 → te = false → trace = t0⌝ ∗
        txn.txnResponseIs skip (W64 (log.length : Int)) (mvcc.stateAfter log) resp
          (W64 (mvcc.writeRev log (txn.txnChs log t) : Int)) t
          (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).1
          (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).2.2 ∗
        txn.respHdrOwn (structFieldRef etcdserverpb.TxnResponse go!"Header" resp) ∗ txn.txnRespRt resp ∗
        txn.leasesKnown L (mvcc.stateAfter (mvcc.commitLog log (txn.txnChs log t))) ∗
        lease.lessorUserW (mvccLeases γ) L
          (mvcc.leaseItemsOf (mvcc.stateAfter (mvcc.commitLog log (txn.txnChs log t)))) w ∗
        (if txn.txnReadonly t then iprop(Pre ∗ Qr σr)
         else iprop(∃ σw : MvccState, ⌜σw.log = log⌝ ∗ Qw σw)))) }}

/-- **`Txn(...)` at a reader** (the server's read-only transactions): a read-only request, the
read transaction at the state `σ` of the caller's update (`Q σ`), any context. One of `checkTxn`'s
errors for a read-only transaction (`checkRoErrIs`: a range's); or the server's run at `σ.log`, each get at the
revision it names (`logRes`; 2026-12-24, until then `0`), one the store has (`getsRevIn`),
header revision `σ.rev`; or the context done during a range: `fmt.Errorf`'s error with
`executeTxn`'s prefix (`txnRangeErr`), the response partly filled. (kvscw, #84, 2026-12-06: were
`checkErrIs` and `mvcc.ctxErrorf`, which admitted the put check's errors and any prefix.) A zap logger (`txn` logs a read-only
transaction's error through it; premise fixes 6).

(Strict M1, 2026-11-05: restated over mvcc's API as `notes/mvcc-api-clients/TxnSpecs.lean`
drafts it, frozen; `notes/mvcc-api-clients/clients-txn.md`. #81 D12kv, 2026-12-05, ledger of that date: and,
on success, the reply's runtime cells, `txn.txnRespRt`, as `specSole`'s.) -/
abbrev txn.Txn.specRead : Prop :=
  ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (lg rt : Loc) (shared : Bool)
    (kv le : GoInterface) (skip : Bool) (γ : MvccName) (t : TxnModel) (ot : Option Loc) (te : Bool)
    (Q : MvccState → IProp GF),
  {{ pkgInit ∗ mvcc.api.isMvcc kv γ ∗ mvcc.api.mvccReaders γ 1 ∗
      txn.isTxnLessor le (mvccLeases γ) ∗
      txn.txnRequestIs rt t ∗ mvcc.txnCtx ctx cd ∗ traceutil.ctxTraceIs ctx ot ∗
      traceutil.ownTraceOpt ot te ∗ zapLoggerOk lg ∗ ⌜txn.txnReadonly t = true ∧ txn.txnGetsOk t⌝ ∗
      txn.readAU γ Q }}
    (App (App (App (App (App (App (App (Val (@! txn.Txn)) (Val #(GoInterface.ok ctx))) (Val #lg))
      (Val #rt)) (Val #shared)) (Val #kv)) (Val #le)) (Val #skip))
  {{ (resp trace : Loc) (err : GoInterface), RET (PairV (PairV #resp #trace) #err);
      mvcc.api.mvccReaders γ 1 ∗ ∃ σ : MvccState, Q σ ∗ ⌜txn.Reach σ⌝ ∗
        ((⌜resp = null ∧ trace = null ∧ err ≠ GoInterface.nil⌝ ∗ txn.checkRoErrIs err ∗
          (∃ (t' : Loc) (te' : Bool), traceutil.ownTrace t' te' ∗
            ⌜∀ t0, ot = some t0 → te = false → t' = t0⌝)) ∨
         (⌜err = GoInterface.nil ∧ trace ≠ null⌝ ∗
           (∃ te' : Bool, traceutil.ownTrace trace te') ∗ ⌜∀ t0, ot = some t0 → te = false → trace = t0⌝ ∗
           ⌜txn.getsRevIn σ.crev (σ.rev : Int) (t.branch (txn.txnOk (mvcc.stateAfter σ.log) t))⌝ ∗
           txn.txnResponseIs skip (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) resp (W64 (σ.rev : Int)) t
             (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log) t).1
             (txn.logRes σ.log t) ∗
           txn.respHdrOwn (structFieldRef etcdserverpb.TxnResponse go!"Header" resp) ∗ txn.txnRespRt resp) ∨
         (⌜trace ≠ null⌝ ∗ (∃ te' : Bool, traceutil.ownTrace trace te') ∗
           ⌜∀ t0, ot = some t0 → te = false → trace = t0⌝ ∗
           txn.txnRangeErr err ∗ mvcc.ctxErrorfAt go!"applyTxn: failed Range: " err ∗ txn.roTxnRespRd resp ∗
           txn.txnRespPartRt resp ∗
           txn.respHdrOwn (structFieldRef etcdserverpb.TxnResponse go!"Header" resp))) }}

/-- **`Txn`'s spec**: at the sole writer (`specSole`, the apply thread) and at a reader
(`specRead`, the server's read-only transactions); one function's two triples, by caller. -/

abbrev txn.Txn.spec : Prop := txn.Txn.specSole (GF := GF) ∧ txn.Txn.specRead (GF := GF)

end spec

end EtcdGrove
end Perennial

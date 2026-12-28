/-
`store__Read` (kvstore_txn.go). Lean-first (no Rocq counterpart); see `InvStore.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.ReadCbC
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

/-- `s.Read(mode, trace)` opens a read transaction of the committed log at its last revision:
the transaction holds `s.mu` shared and a snapshot of the bucket, both taken under `s.revMu`.
The log read is pinned between the caller's certificate and its revision tokens: it extends
the certificate's log `log₀` (`s.revMu` holds half the committed log's authority), and the
caller's `m` tokens, with the writer's, are among the budget's (`s.revMu` holds half its
authority): `log.length + m + 3 ≤ 2 ^ 63`. (With every token not spent and the certificate of
the last log committed, the log read is that log: the txn package's sole writer.) With `m = 0`
(`ownToks_0`) and `log₀ = []` (`idxCert_nil`), both ghost updates, it is the spec without
them.

**The compaction revision** (2026-10-13, unit 6a): the transaction observes the compaction
revision `crev` (`s.compactMainRev`, read under both locks, `firstRev`; fixed until `End`, since
`Compact` updates it holding `s.mu` exclusively), at or above the caller's lower bound `c` (with
`store.Compact`'s `crevLb` after a compaction at `rev`: `rev ≤ crev`), a revision of `log` (or
`-1`); the reader's tag `Z` (persistent) is carried to `End`. The readers' statement (a store
never compacted, `storeReader`: `crev = -1`) is `specR`, a corollary (`spec_R`, `ReaderSpecs.lean`). A caller lending a fraction of the committed log's authority
(`logLent`, unit W-K) learns the log read is the one it names. 
The transaction's compaction revision is permitted (`crevPermAt`, C3's store law, 2026-11-02).
(Stage 2 of the mvcc API, 2026-11-05) the caller's read callback (`readCb`) runs at the read, under
`s.revMu`, with its slot of the API's view at the log read: a read's update fires there (§3); its
result `F log` is returned. (M4, track B, 2026-11-06) The callback is given the compaction revision
too (`readCbC`: the slot's, which is the transaction's), and its result `F log crev` returned. The
transaction is returned without its trace (`isTxnReadT` at `True`), the trace given back (the API's
`KV.Read` returns the caller's `ownTrace trace te` itself). (Track A, request 3, 2026-11-06) The
reader under a later (its first step strips it: a pool's loan, `rdSupply`, is under one). -/
abbrev mvcc.store.Read.spec : Prop :=
  ∀ (s : Loc) (γ : mvcc.StoreNames) (mode : w32) (trace : Loc) (m : Nat) (log₀ : mvcc.Log) (te : Bool)
    (c : Int) (Z : IProp GF) (oa : Option (Qp × mvcc.Log)) (F : mvcc.Log → Int → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.isStore s γ ∗ ▷ mvcc.storeReaderC s γ ∗ □ Z ∗ ownToks γ.revs m ∗ mvcc.idxCert γ.idx log₀ ∗
      mvcc.crevLb γ.idx c ∗ ⌜trace ≠ null⌝ ∗ traceutil.ownTrace trace te ∗ mvcc.logLent γ.idx oa ∗
      mvcc.readCbC γ F }}
    (App (App (Val (s @!! go.GoType.PointerType store.ty @!! go!"Read")) (Val #mode)) (Val #trace))
  {{ (mw : Loc), RET #(interface.mkOk (go.GoType.PointerType metricsTxnWrite.ty) #mw);
      ∃ (log : mvcc.Log) (rev : w64) (crev : Int), mvcc.isTxnReadT mw s γ trace log rev crev Z iprop(True) ∗
        traceutil.ownTrace trace te ∗
        ownToks γ.revs m ∗ mvcc.crevLb γ.idx crev ∗ mvcc.crevPermAt γ crev ∗ mvcc.certOk γ log ∗
        ⌜log₀ <+: log ∧ log.length + m + 3 ≤ 2 ^ 63 ∧ c ≤ crev⌝ ∗ mvcc.logLent γ.idx oa ∗
        ⌜∀ q L, oa = some (q, L) → log = L⌝ ∗ F log crev }}

/-- **`s.Read(mode, trace)` lock-only** (M6b-1, 2026-12-10; `TxnBare.lean`): `Rev()`/`FirstRev()` with the
`Rev` right. The caller brings a slot of each of the store's two locks (`revSlot`, under a later: a
thread pool's loan) and its thread's level-`0` token, which the backend's lock-only read (`bareRdC`, in
`SharedBufReadTxMode`: `mode` is not `ConcurrentReadTxMode`) takes for the shared read transaction's lock;
no reader of the store's readers' pool, nothing read. The caller's read callback runs at the read, under
`s.revMu`, as in `spec`, and its result `F log crev` is returned with the transaction (`isTxnBare`) at the
log read and the compaction revision observed. As in `spec`, a caller lending a fraction of the committed
log's authority (`logLent`) learns the log read is the one it names. -/
abbrev mvcc.store.Read.specBare : Prop :=
  ∀ (s : Loc) (γ : mvcc.StoreNames) (mode : w32) (trace : Loc)
    (oa : Option (Qp × mvcc.Log)) (F : mvcc.Log → Int → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      mvcc.isStore s γ ∗ ▷ mvcc.revSlot s γ ∗ levelTok 0 ∗ ⌜mode ≠ W32 1⌝ ∗ ⌜trace ≠ null⌝ ∗
      mvcc.logLent γ.idx oa ∗ mvcc.readCbC γ F }}
    (App (App (Val (s @!! go.GoType.PointerType store.ty @!! go!"Read")) (Val #mode)) (Val #trace))
  {{ (mw : Loc), RET #(interface.mkOk (go.GoType.PointerType metricsTxnWrite.ty) #mw);
      ∃ (log : mvcc.Log) (rev : w64) (crev : Int), mvcc.isTxnBare mw s γ trace log rev crev ∗
        ⌜2 ≤ log.length ∧ log.length < 2 ^ 63⌝ ∗ mvcc.logLent γ.idx oa ∗
        ⌜∀ q L, oa = some (q, L) → log = L⌝ ∗ F log crev }}

end spec

end EtcdGrove
end Perennial

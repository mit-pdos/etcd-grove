/-
Linked additive timer-handoff API results for `mvcc.api.New.specT` (Interval 2, #92 7705340581):
links `compactLockfree.wp_proofAtShare` -> `NewStore.wp_proofT` -> `newWatchableStore.wp_proofT` ->
`mvccNew.wp_proofT` -> `mvcc.api.New.wp_proofT` to `mvcc.Link` and `backend.Link`.

Linking module (`Results.lean` under `storage/mvcc/Api/NewTimer/`): zero edits to `ApiResults.lean`,
`etc/api/mvcc.txt`, existing mvcc specs, or the trusted boundary.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.NewStoreTimer
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.NewTimerApi
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc
namespace api

open Iris

section linked_newT
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [backend_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem mvcc_wp_compactLockfreeQ :
    mvcc.store.compactLockfree.specQ (GF := GF) (hG := hG) := by
  intro s γ rev cp P hk Pre Q Post dq X Y q
  exact mvcc.store.compactLockfree.wp_proofAtShare q
    mvcc.store.wp_checkPrevCompactionCompleted mvcc.store.wp_updateCompactRev
    traceutil.wp_TODO mvcc.store.wp_compact s γ rev cp P hk Pre Q Post dq X Y

theorem mvcc_wp_NewStoreT :
    mvcc.NewStore.specT (GF := GF) (hG := hG) :=
  mvcc.NewStore.wp_proofT
    zap.wp_NewNop mvcc.wp_newTreeIndex schedule.wp_NewFIFOScheduler mvcc.wp_NewHashStorage
    schema.wp_UnsafeCreateMetaBucket mvcc.store.wp_restore mvcc_wp_compactLockfreeQ

theorem mvcc_wp_newWatchableStoreT :
    newWatchableStore.specT (GF := GF) (hG := hG) :=
  newWatchableStore.wp_proofT
    zap.wp_NewNop mvcc_wp_NewStoreT mvcc.wp_newWatcherGroup adt.wp_ownIvt_split
    mvcc.watchableStore.wp_Write traceutil.wp_TODO

theorem mvcc_wp_NewT :
    mvccNew.specT (GF := GF) (hG := hG) :=
  mvccNew.wp_proofT
    mvcc_wp_newWatchableStoreT mvcc.watchableStore.wp_syncWatchersLoop
    mvcc.watchableStore.wp_syncVictimsLoop

/-- Linked additive timer-handoff proof of `mvcc.api.New.specT`, using real `mvcc.Link` and
`backend.Link` proofs with zero `sorry` and zero new axioms. -/
theorem mvccApi_New_wp_proofT [HasExt reflectExt] :
    mvcc.api.New.specT (GF := GF) (hG := hG) :=
  mvcc.api.New.wp_proofT
    mvcc_wp_NewT backend.readTx.wp_UnsafeForEach backend.backend.wp_ConcurrentReadTx
    backend.backend.wp_ReadTx backend.backend.wp_BatchTx backend.backend.wp_ForceCommit
    backend.backend.wp_Size backend.backend.wp_SizeInUse backend.concurrentReadTx.wp_RLock
    backend.concurrentReadTx.wp_RUnlock backend.concurrentReadTx.wp_UnsafeRange
    backend.readTx.wp_RLock backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
    backend.readTx.wp_RLockBare backend.readTx.wp_RUnlockBare
    backend.batchTxBuffered.wp_LockInsideApply backend.batchTxBuffered.wp_LockOutsideApply
    backend.batchTxBuffered.wp_UnsafeSeqPut backend.batchTxBuffered.wp_Unlock
    backend.batchTxBuffered.wp_UnsafeRange backend.batchTxBuffered.wp_UnsafeCreateBucket
    backend.batchTxBuffered.wp_UnsafeDelete schema.bucket.wp_ID schema.bucket.wp_Name
    schema.bucket.wp_IsSafeRangeBucket backend.backend.wp_LockForSafeRangeDelete
    backend.backend.wp_UnlockForSafeRangeDelete backend.batchTxBuffered.wp_UnsafePut
    traceutil.wp_TODO mvcc.store.wp_Write

end linked_newT

end api
end mvcc
end EtcdGrove
end Perennial

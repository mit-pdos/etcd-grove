/- Link the Restore proofs with the same fractional compaction rule as New. -/
module
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.RestoreTimerApi
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.RestoreTimerClient
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.NewTimer.Results
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.store__Restore
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.watchableStore__Restore

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.mvcc.api
open Iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [backend_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

theorem mvcc_wp_storeRestoreT :
    mvcc.store.Restore.specT (GF := GF) (hG := hG) :=
  mvcc.store.Restore.wp_timer schedule.Scheduler.wp_Stop mvcc.wp_newTreeIndex
    schedule.wp_NewFIFOScheduler mvcc.store.wp_restore mvcc_wp_compactLockfreeQ

theorem mvcc_wp_watchableRestoreT :
    mvcc.watchableStore.Restore.specT (GF := GF) (hG := hG) :=
  mvcc.watchableStore.Restore.wp_timer mvcc_wp_storeRestoreT
    mvcc.wp_newWatcherGroup mvcc.watcherGroup.wp_add

theorem mvcc_wp_KVRestoreT [HasExt reflectExt] (ty : go.GoType) (v : val) :
    KV.Restore.contractT (GF := GF) ty v :=
  KV.Restore.wp_apiT mvcc_wp_storeRestoreT mvcc_wp_watchableRestoreT
    backend.readTx.wp_UnsafeForEach backend.backend.wp_ConcurrentReadTx backend.backend.wp_ReadTx
    backend.backend.wp_BatchTx backend.backend.wp_ForceCommit backend.backend.wp_Size
    backend.backend.wp_SizeInUse backend.concurrentReadTx.wp_RLock backend.concurrentReadTx.wp_RUnlock
    backend.concurrentReadTx.wp_UnsafeRange backend.readTx.wp_RLock backend.readTx.wp_RUnlock
    backend.readTx.wp_UnsafeRange backend.readTx.wp_RLockBare backend.readTx.wp_RUnlockBare
    backend.batchTxBuffered.wp_LockInsideApply backend.batchTxBuffered.wp_LockOutsideApply
    backend.batchTxBuffered.wp_UnsafeSeqPut backend.batchTxBuffered.wp_Unlock
    backend.batchTxBuffered.wp_UnsafeRange backend.batchTxBuffered.wp_UnsafeCreateBucket
    backend.batchTxBuffered.wp_UnsafeDelete schema.bucket.wp_ID schema.bucket.wp_Name
    schema.bucket.wp_IsSafeRangeBucket backend.backend.wp_LockForSafeRangeDelete
    backend.backend.wp_UnlockForSafeRangeDelete backend.batchTxBuffered.wp_UnsafePut ty v

end Perennial.EtcdGrove.mvcc.api

/- Link the Restore proofs with the same fractional compaction rule as New. -/
module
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

end Perennial.EtcdGrove.mvcc.api

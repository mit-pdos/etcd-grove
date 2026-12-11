/- Lean-first (no Rocq counterpart).

**The lent (crash-mode) first start's `Start`, linked** (d4-hSC lentstart, 2026-12-11; #92 7615765770: with E's swap at
`Pm := True`, theorem A's path takes the lent `Start`): `EtcdServer.wp_StartL L`, `Start.spec (some L) srvStopLeft`,
from `Start.wp_proof` and `start.wp_proof` at the mode over `run.wp_proofG (some L) srvStopLeft`, its stop's cleanup
`stop_cleanup_crash` (`StopCrash.lean`, `stopCleanupImage.specCrash`) and every other callee the generated `Link.lean`'s
`wp_Start` uses. The apply loop's batch at the mode is `applyAll.wp_proofBatch (some L)` (`wp_applyAllBatchL`), over the
mode's two facts: the ticket monotone (`SrvLent.TkMono`) and the store's floor raise at the snapshot's durable commit
(`SrvLent.rmOpt (some L)`, `SnapOwnLSnap.lean`: the P15 2+3 batch's law, a hypothesis until it lands); its snapshot
arm at the mode, `applyAll.specSnapM (some L)`, is a hypothesis (branch `d4-hsc-aasnap/2026-12-11`).

Hand-written (gen-link links `wp_Start` only at `none`); a linking module by its name (`*Linked`, `etc/tier-check.py`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapOwnLSnap

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org go_etcd_io.raft.v3

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`applyAll`'s batch at a lent first start**, linked: `applyAll.wp_proofBatch (some L)` at `Link.lean`'s callees
(`wp_applyAll`'s), over the mode's ticket monotonicity and floor raise. -/
theorem EtcdServer.wp_applyAllBatchL [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (L : SrvLent GF) (hmono : L.TkMono) (hrm : SrvLent.rmOpt (GF := GF) (some L)) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) :=
  EtcdServer.applyAll.wp_proofBatch (some L) hmono hrm EtcdServer.wp_applySnapshot EtcdServer.wp_applyEntries EtcdServer.wp_Backend EtcdServer.wp_Logger backend.wp_VerifyBackendConsistency EtcdServer.wp_snapshotIfNeededAndCompactRaftLog raftpb.Message.wp_GetTerm EtcdServer.wp_createMergedSnapshotMessage EtcdServer.wp_sendMergedSnap raftpb.Message.wp_GetTo EtcdServer.wp_ReportSnapshot mvcc.api.mvccApi_shapes_law mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds mvcc.api.mvccApi_mvccImage_snapshot_law_holds mvcc.api.mvccApi_mvccBackend_join_law_holds mvcc.api.mvccApi_mvccBackend_excl_law_holds backend.backend.wp_Snapshot storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket wp_IsEmptySnap consistentIndex.wp_SetRaftTerm

/-- **`run` at a lent first start**, linked: `run.wp_proofG (some L) srvStopLeft` with the stop's cleanup at the crash
mode (`stop_cleanup_crash`) and the apply loop's specs at the mode as hypotheses. -/
theorem EtcdServer.wp_runL [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (L : SrvLent GF)
    (hAB : EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L))
    (hAS : EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L)) :
    EtcdServer.run.spec (GF := GF) (hG := hG) (some L) srvStopLeft :=
  EtcdServer.run.wp_proofG (some L) srvStopLeft schedule.Scheduler.wp_Stop raftNode.wp_stop
    (stop_cleanup_crash EtcdServer.wp_Cleanup storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave
      backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID
      schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket mvcc.api.mvccApi_mvccReaders_split_law_holds
      mvcc.api.mvccApi_mvccClosed_rest_law_holds mvcc.api.mvccApi_mvccBackend_join_law_holds
      srvTermPos_of_cluster_holds auth.authStore.wp_Close L)
    hAB hAS EtcdServer.wp_Logger raftpb.SnapshotMetadata.wp_GetIndex raftpb.SnapshotMetadata.wp_GetTerm
    schedule.wp_NewFIFOScheduler EtcdServer.wp_getLead EtcdServer.wp_setLead EtcdServer.wp_isLeader
    notify.Notifier.wp_Notify v2stats.ServerStats.wp_BecomeLeader EtcdServer.wp_getCommittedIndex
    EtcdServer.wp_setCommittedIndex raftNode.wp_start raftNode.wp_apply schedule.wp_NewJob
    schedule.Scheduler.wp_Schedule

/-- **`start` at a lent first start**, linked (`Link.lean`'s `wp_start` with `wp_runL` for `wp_run`). -/
theorem EtcdServer.wp_startL [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (L : SrvLent GF)
    (hAB : EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L))
    (hAS : EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L)) :
    EtcdServer.start.spec (GF := GF) (hG := hG) (some L) srvStopLeft :=
  EtcdServer.start.wp_proof EtcdServer.wp_Logger zap.Logger.wp_Info zap.wp_String zap.wp_Uint64 wait.wp_New
    wait.wp_NewTimeList wait.timeList.wp_Wait wait.timeList.wp_Trigger read.wp_NewRead notify.wp_NewNotifier
    EtcdServer.wp_MemberID EtcdServer.wp_Cluster membership.RaftCluster.wp_ID types.ID.wp_String
    semver.Version.wp_String version.wp_Cluster prometheus.GaugeVec.wp_With (EtcdServer.wp_runL L hAB hAS)
    EtcdServer.wp_ApplyWait EtcdServer.wp_Done EtcdServer.wp_Stopping EtcdServer.wp_LeaderChanged
    EtcdServer.wp_FirstCommitInTermNotify EtcdServer.wp_NextRequestID EtcdServer.wp_RequestTimeout
    EtcdServer.wp_AppliedIndex raftNode.wp_ReadState raftNode.wp_ReadIndex srvApi_wp_Status

/-- **`Start` at a lent first start**, linked (`Link.lean`'s `wp_Start` with `wp_startL` for `wp_start`): for every lent
mode `L`, over its ticket's monotonicity, its floor raise and the snapshot arm at it. -/
theorem EtcdServer.wp_StartL [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    ∀ L : SrvLent GF, L.TkMono → SrvLent.rmOpt (GF := GF) (some L) →
      EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L) →
      EtcdServer.Start.spec (GF := GF) (hG := hG) (some L) srvStopLeft := fun L hmono hrm hAS =>
  EtcdServer.Start.wp_proof (EtcdServer.wp_startL L (EtcdServer.wp_applyAllBatchL L hmono hrm) hAS) EtcdServer.wp_GoAttach EtcdServer.wp_Logger
    EtcdServer.wp_adjustTicks EtcdServer.wp_publishV3 config.ServerConfig.wp_ReqTimeout EtcdServer.wp_purgeFile
    wp_monitorFileDescriptor EtcdServer.wp_monitorClusterVersions EtcdServer.wp_monitorStorageVersion
    read.Read.wp_LinearizableReadLoop EtcdServer.wp_monitorKVHash EtcdServer.wp_monitorCompactHash
    EtcdServer.wp_monitorDowngrade

end linked

end EtcdGrove
end Perennial

/- I-L. The linked batch and run loop at the installed writer. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartLentLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterBatchPhysical

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.cindex
  _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.etcdserver
  _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org go_etcd_io.raft.v3

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open etcd_dist.Skel
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

/-- I-L. The actual apply loop with the installed writer and its raw-map invariant.
The remaining entry handler is exactly the normal-entry handler at the same two indices. -/
theorem EtcdServer.wp_applyWriter [HasExt reflectExt] (γil : GName)
    (hNormal : EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG)
      (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil) (fun γr k0 ls => srvPr γr k0 ls)) :
    EtcdServer.apply.spec (GF := GF) (hG := hG)
      (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil) (fun γr k0 ls => srvPr γr k0 ls) :=
  EtcdServer.apply.wp_proofAt _ _ (writerEntryOps γil)
    zap.Logger.wp_Debug zap.wp_Int' zap.wp_Uint64 zap.wp_Stringer consistentIndex.wp_ConsistentIndex
    consistentIndex.wp_SetConsistentApplyingIndex consistentIndex.wp_SetConsistentIndex
    raftpb.Entry.wp_GetIndex raftpb.Entry.wp_GetTerm raftpb.Entry.wp_GetType hNormal
    EtcdServer.wp_setAppliedIndex EtcdServer.wp_setTerm pbutil.wp_MustUnmarshalMessage
    EtcdServer.wp_applyConfChange raftpb.ConfChange.wp_GetId membership.RaftCluster.wp_Members
    mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds

/-- I-L. Run the batch at the writer using the installed apply loop.
The image window k0 stays fixed even when the recovered voter count differs. -/
theorem EtcdServer.wp_writerBatchAt [HasExt reflectExt] (γil : GName)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF) (L : SrvLent GF) (hok : L.startOk)
    (ha : EtcdServer.apply.spec (GF := GF) (hG := hG) (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil) prs) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil) prs :=
  EtcdServer.applyAll.wp_proofBatchLink _ prs (some L) hok.1 hok.2.1 EtcdServer.wp_applySnapshot
    (EtcdServer.applyEntries.wp_proofBatchLink _ prs raftpb.Entry.wp_GetIndex ha)
    EtcdServer.wp_Backend EtcdServer.wp_Logger backend.wp_VerifyBackendConsistency
    (fun k0 => EtcdServer.snapshotIfNeededAndCompactRaftLog.wp_proofBatchLink _ (fun γr ls => prs γr k0 ls)
      EtcdServer.wp_shouldSnapshotToDisk EtcdServer.wp_shouldSnapshotToMemory
      (EtcdServer.snapshot.wp_proofLink _ (fun γr ls => prs γr k0 ls) (fun γ γr lw => lkMoveK_writer γ γr.raft.raft lw γr k0 γil)
        EtcdServer.wp_Logger EtcdServer.wp_MemberID types.ID.wp_String EtcdServer.wp_KV mvcc.api.mvccApi_shapes_law
        MemoryStorage.wp_CreateSnapshot errors.wp_Is consistentIndex.wp_ConsistentIndex
        wp_verifyConsistentIndexIsLatest raftpb.SnapshotMetadata.wp_GetIndex zap.Logger.wp_Info
        zap.wp_Uint64 zap.wp_String zap.wp_Bool
        storage.BackendHooks.wp_OnPreCommitUnsafe
        consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange
        schema.bucket.wp_ID schema.bucket.wp_Name
        schema.bucket.wp_IsSafeRangeBucket
        srvTermPos_of_cluster_holds) EtcdServer.wp_compactRaftLog)
    raftpb.Message.wp_GetTerm EtcdServer.wp_createMergedSnapshotMessage EtcdServer.wp_sendMergedSnap
    raftpb.Message.wp_GetTo EtcdServer.wp_ReportSnapshot mvcc.api.mvccApi_shapes_law
    mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds
    mvcc.api.mvccApi_mvccImage_snapshot_law_holds mvcc.api.mvccApi_mvccBackend_join_law_holds
    mvcc.api.mvccApi_mvccBackend_excl_law_holds backend.backend.wp_Snapshot
    storage.BackendHooks.wp_OnPreCommitUnsafe
    consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange
    schema.bucket.wp_ID schema.bucket.wp_Name
    schema.bucket.wp_IsSafeRangeBucket wp_IsEmptySnap consistentIndex.wp_SetRaftTerm

/-- I-L. The writer batch at the committed backend's nontrivial rest predicate. -/
theorem EtcdServer.wp_writerBatchPhysical [HasExt reflectExt] (γil : GName) (L : SrvLent GF) (hok : L.startOk)
    (hNormal : EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG)
      (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil) (fun γr k0 ls => srvPr γr k0 ls)) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L)
      (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil) (fun γr k0 ls => srvPr γr k0 ls) :=
  EtcdServer.wp_writerBatchAt γil _ L hok (EtcdServer.wp_applyWriter γil hNormal)

/-- I-L. The original batch instance with the plain raw-map predicate. -/
theorem EtcdServer.wp_writerBatch [HasExt reflectExt] (γil : GName) (L : SrvLent GF) (hok : L.startOk)
    (ha : EtcdServer.apply.spec (GF := GF) (hG := hG) (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil)) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil) :=
  EtcdServer.wp_writerBatchAt γil (fun _ _ _ _ => iprop(True)) L hok ha

/-- I-L. Combine the writer batch with the snapshot branch of run. -/
theorem EtcdServer.wp_writerRun [HasExt reflectExt] (γil : GName) (L : SrvLent GF) (hok : L.startOk)
    (ha : EtcdServer.apply.spec (GF := GF) (hG := hG) (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil)) :
    EtcdServer.run.spec (GF := GF) (hG := hG) (some L) srvStopLeft (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil) :=
  EtcdServer.wp_runL_of_batch _ (fun γr k0 lw => snapLink_writer γr lw k0 γil) L hok.2.2
    (EtcdServer.wp_writerBatch γil L hok ha)

end linked
end EtcdGrove
end Perennial

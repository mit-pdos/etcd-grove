/- I-L. (codex-1, #92 7685166949; checked on `36ca3de8324`, `/shared/tmp/zeldovich-proving-3/hloan-codex1/StageNames.lean`)
**The installed writer selected at the Stage 1 names**: the link and the raw-map predicate chosen on the same `ReadNames`
(`stageLink`, `stagePr`): at `stageNames` (no lease, no auth) the installed writer's (`writerLink`, `srvPr`,
`installedSelection`), elsewhere the server's default, where the default proof applies. The writer's `hNormal` is then
`specOnStage` (`ApplyNormalF.lean`: `specOn` with `stageNames γr`), and the mode restriction stays out of the generic
apply, applyEntries and applyAll proofs (`selectedBatch`). -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterBatchLinked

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

open go_etcd_io.etcd.api.v3
set_option maxHeartbeats 1600000

open Classical in
def stageLink (γil : GName) (γr : ReadNames) (k0 : Nat) (lw : GName) : TLink GF :=
  if stageNames γr then writerLink (srvLink γr.raft.raft lw) γr k0 γil else srvLink γr.raft.raft lw

open Classical in
def stagePr (γr : ReadNames) (k0 : Nat) (ls : GName) : GMap GoString backend.BktData → IProp GF :=
  if stageNames γr then srvPr γr k0 ls else fun _ => iprop(True)

theorem stageOps (γil : GName) : EntryLinkOps (GF := GF) (stageLink γil) stagePr where
  move γ γr k0 lw := by
    unfold stageLink
    split
    · exact (writerEntryOps γil).move γ γr k0 lw
    · exact EntryLinkOps.srv.move γ γr k0 lw
  advance γ γr k0 lw := by
    unfold stageLink
    split
    · exact (writerEntryOps γil).advance γ γr k0 lw
    · exact EntryLinkOps.srv.advance γ γr k0 lw
  skip γ s i γr lw E k0 := by
    unfold stageLink
    split
    · exact (writerEntryOps γil).skip γ s i γr lw E k0
    · exact EntryLinkOps.srv.skip γ s i γr lw E k0
  close γ TM γr lw E k0 := by
    unfold stageLink stagePr
    by_cases h : stageNames γr
    · rw [ite_eq_left h, ite_eq_left h]
      exact (writerEntryOps γil).close γ TM γr lw E k0
    · rw [ite_eq_right h, ite_eq_right h]
      exact EntryLinkOps.srv.close γ TM γr lw E k0

theorem selectedNormal (γil : GName)
    (hd : EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG))
    (hw : EtcdServer.applyEntryNormal.specOnStage (GF := GF) (hG := hG)
      (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil) (fun γr k0 ls => srvPr γr k0 ls)) :
    EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG) (stageLink γil) stagePr := by
  intro s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hm hrt hb
  by_cases h : stageNames γr
  · simp only [stageLink, stagePr, ite_eq_left h]
    exact hw s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hm hrt hb h trivial
  · simp only [stageLink, stagePr, ite_eq_right h]
    exact hd s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hm hrt hb

theorem EtcdServer.wp_applySelected (γil : GName)
    (hNormal : EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG)
      (stageLink γil) stagePr) :
    EtcdServer.apply.spec (GF := GF) (hG := hG)
      (stageLink γil) stagePr :=
  EtcdServer.apply.wp_proofAt _ _ (stageOps γil)
    zap.Logger.wp_Debug zap.wp_Int' zap.wp_Uint64 zap.wp_Stringer consistentIndex.wp_ConsistentIndex
    consistentIndex.wp_SetConsistentApplyingIndex consistentIndex.wp_SetConsistentIndex
    raftpb.Entry.wp_GetIndex raftpb.Entry.wp_GetTerm raftpb.Entry.wp_GetType hNormal
    EtcdServer.wp_setAppliedIndex EtcdServer.wp_setTerm pbutil.wp_MustUnmarshalMessage
    EtcdServer.wp_applyConfChange raftpb.ConfChange.wp_GetId membership.RaftCluster.wp_Members
    mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds
theorem EtcdServer.wp_selectedBatchAt (γil : GName)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF) (L : SrvLent GF) (hok : L.startOk)
    (ha : EtcdServer.apply.spec (GF := GF) (hG := hG) (stageLink γil) prs) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) (stageLink γil) prs :=
  EtcdServer.applyAll.wp_proofBatchLink _ prs (some L) hok.1 hok.2.1 EtcdServer.wp_applySnapshot
    (EtcdServer.applyEntries.wp_proofBatchLink _ prs raftpb.Entry.wp_GetIndex ha)
    EtcdServer.wp_Backend EtcdServer.wp_Logger backend.wp_VerifyBackendConsistency
    (fun k0 => EtcdServer.snapshotIfNeededAndCompactRaftLog.wp_proofBatchLink _ (fun γr ls => prs γr k0 ls)
      EtcdServer.wp_shouldSnapshotToDisk EtcdServer.wp_shouldSnapshotToMemory
      (EtcdServer.snapshot.wp_proofLink _ (fun γr ls => prs γr k0 ls) (fun γ γr lw => (stageOps γil).move γ γr k0 lw)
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
theorem selectedBatch (γil : GName) (L : SrvLent GF) (hok : L.startOk)
    (hw : EtcdServer.applyEntryNormal.specOnStage (GF := GF) (hG := hG)
      (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil) (fun γr k0 ls => srvPr γr k0 ls)) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) (stageLink γil) stagePr :=
  EtcdServer.wp_selectedBatchAt γil _ L hok (EtcdServer.wp_applySelected γil (selectedNormal γil (EtcdServer.applyEntryNormal.spec_on EtcdServer.wp_applyEntryNormal) hw))

theorem installedSelection (γil : GName) (γr : ReadNames) (k0 : Nat) (lw ls : GName)
    (hlm : γr.kv.lm = .none) (hau : γr.kv.au = false) :
    stageLink (GF := GF) γil γr k0 lw = writerLink (srvLink γr.raft.raft lw) γr k0 γil ∧
      stagePr (GF := GF) γr k0 ls = srvPr γr k0 ls := by
  simp only [stageLink, stagePr, ite_eq_left (show stageNames γr from ⟨hlm, hau⟩), and_self]

theorem selectedSnap (γil : GName) (γr : ReadNames) (k0 : Nat) (lw : GName) :
    SnapLink (GF := GF) γr lw (stageLink γil γr k0 lw) := by
  unfold stageLink
  split
  · exact snapLink_writer γr lw k0 γil
  · exact snapLink_srvLink γr lw

end linked
end EtcdGrove
end Perennial

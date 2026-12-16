/- Stage 1. The normal-entry proof and the membership proof share the same
installed hook and writer. At a membership close the hook lends the write
evidence just as it does at a normal close. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeasePrimaryEntryLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshFreezeCi
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClaimSnapLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterStageLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.StageSelCr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingHooks
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreezeLawsLinked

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

private theorem applyCr [HasExt reflectExt] (γil : GName) (qo : Option Qp) (W : WriterPr GF)
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF}
    {Tripc : Cluster → w64 → w64 → w64 → IProp GF} {TMsc : Cluster → TMFam GF}
    -- (ledger "Amendment D1 held family, layer 2") the server view's held family, carried
    {TMsch : Cluster → ApplyNames → TMFam GF}
    (hci : ∀ cl greg gdn i t rt, Tripc cl i t rt ⊢ CIPc cl greg gdn i t rt)
    {tk : Option (ApplyLeaseTicket GF)}
    (hN : EtcdServer.applyEntryNormal.specOnCr (tk := tk) (GF := GF) (hG := hG)
      (fun γr _ w => crLink γr w γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo CIPc Tripc
      (crHookAt Tripc (qo.getD (1 : Qp).half)) (TMsc := TMsc) (TMsch := TMsch)
      (Chan := fun γ w => { srvApi.srvChan γ w with loan := true })) :
    EtcdServer.apply.specTicket (GF := GF) (hG := hG) tk (selCrLink γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo CIPc Tripc
      (crHookAt Tripc (qo.getD (1 : Qp).half)) (TMsc := TMsc) (TMsch := TMsch)
      (Chan := fun γ w => { srvApi.srvChan γ w with loan := true }) :=
  EtcdServer.apply.wp_proofAtTicket tk _ _ (entryOpsSelCr γil qo W)
    zap.Logger.wp_Debug zap.wp_Int' zap.wp_Uint64 zap.wp_Stringer consistentIndex.wp_ConsistentIndex
    consistentIndex.wp_SetConsistentApplyingIndex consistentIndex.wp_SetConsistentIndex
    raftpb.Entry.wp_GetIndex raftpb.Entry.wp_GetTerm raftpb.Entry.wp_GetType (specOn_selCr γil W (TMsch := TMsch) hN)
    EtcdServer.wp_setAppliedIndex EtcdServer.wp_setTerm pbutil.wp_MustUnmarshalMessage
    EtcdServer.wp_applyConfChange raftpb.ConfChange.wp_GetId membership.RaftCluster.wp_Members
    mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds
    (crHookAt_kit _ CIPc Tripc hci)
    (by
      intro γ ci cl TM lw f
      unfold crHookAt
      iintro ⟨-, %h⟩
      ipureintro; exact fun _ => h)

theorem EtcdServer.wp_applyCrRestart [HasExt reflectExt] (γil g lw : GName) (qo : Option Qp) (W : WriterPr GF)
    (r : Option Nat) (IrB : backend.BNames → IProp GF) (QB : backend.BNames → w64 → IProp GF)
    -- (ledger "Amendment D1 held family, layer 2") the server view's held family, carried
    {TMsch : Cluster → ApplyNames → TMFam GF}
    (tk : Option (ApplyLeaseTicket GF))
    (hpri : NormalPrimaryOps tk (fun γr _ w => crLink γr w γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo (ciSavedAt g)
      (crHookAt srvCITriple (qo.getD (1 : Qp).half)) (fun cl => rtClaimRow cl r lw IrB QB) TMsch) :
    EtcdServer.apply.specTicket (GF := GF) (hG := hG) tk (selCrLink γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo (ciSavedAt g) srvCITriple
      (crHookAt srvCITriple (qo.getD (1 : Qp).half)) (TMsc := fun cl => rtClaimRow cl r lw IrB QB) (TMsch := TMsch)
      (Chan := fun γ w => { srvApi.srvChan γ w with loan := true }) := by
  refine applyCr γil qo W (TMsch := TMsch) ?_
    (EtcdServer.wp_applyEntryNormalCrRestart γil g lw qo W r IrB QB (TMsch := TMsch) tk hpri)
  intro cl greg gdn i t rt
  unfold srvCITriple ciSavedAt srvCIP
  iintro ⟨Hp, %hn, Hr⟩
  isplitl [Hp]
  · iframe Hp; ileft; ipureintro; exact hn
  iright; iexact Hr

theorem EtcdServer.wp_applyCrFresh [HasExt reflectExt] (γil g lw : GName) (qo : Option Qp) (W : WriterPr GF)
    (r : Option Nat) (IrB : backend.BNames → IProp GF) (QB : backend.BNames → w64 → IProp GF)
    (tk : Option (ApplyLeaseTicket GF))
    (hpri : NormalPrimaryOps tk (fun γr _ w => crLink γr w γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo (ciSavedFreshAt g lw)
      (crHookAt (freshCITriple lw) (qo.getD (1 : Qp).half)) (fun cl => freshClaimRow cl r lw IrB QB) (fun cl _ => freshClaimRow cl r lw IrB QB)) :
    EtcdServer.apply.specTicket (GF := GF) (hG := hG) tk (selCrLink γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo (ciSavedFreshAt g lw) (freshCITriple lw)
      (crHookAt (freshCITriple lw) (qo.getD (1 : Qp).half)) (TMsc := fun cl => freshClaimRow cl r lw IrB QB)
      (Chan := fun γ w => { srvApi.srvChan γ w with loan := true }) := by
  refine applyCr γil qo W ?_ (EtcdServer.wp_applyEntryNormalCrFresh γil g lw qo W r IrB QB tk hpri)
  exact (ciKitOk_savedFresh g lw (qo.getD (1 : Qp).half)).2

/-- A batch at one backend generation. Both ways of taking a snapshot
use the same lock family and the same installed writer as the entries. -/
theorem EtcdServer.wp_batchCr [HasExt reflectExt] (γil : GName) (qo : Option Qp) (W : WriterPr GF)
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF}
    {Tripc : Cluster → w64 → w64 → w64 → IProp GF} {TMsc : Cluster → TMFam GF}
    -- (ledger "Amendment D1 held family, layer 2") the server view's held family: the floor raise and both freeze
    -- laws at it (the default's laws by `tmFreezeLawH_of`/`tmFreezeDLawH_of`)
    {TMsch : Cluster → ApplyNames → TMFam GF}
    (L : SrvLent GF) (hmono : SrvLent.monoOpt (some L)) (hrm : SrvLent.rmOptTH TMsc TMsch (some L))
    (hpri : PrimaryLaw L)
    (ha : ∀ (tk : Option (ApplyLeaseTicket GF)),
      NormalPrimaryOps tk (selCrLink γil) (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls)
        qo CIPc (crHookAt Tripc (qo.getD (1 : Qp).half)) TMsc TMsch →
      EtcdServer.apply.specTicket (GF := GF) (hG := hG) tk (selCrLink γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo CIPc Tripc
      (crHookAt Tripc (qo.getD (1 : Qp).half)) (TMsc := TMsc) (TMsch := TMsch)
      (Chan := fun γ w => { srvApi.srvChan γ w with loan := true }))
    (hCP : ∀ cl greg gdn k tm rt, CIPc cl greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt)
    (hFzD : ∀ cl, tmFreezeDLawH (GF := GF) (hG := hG) cl (TMsc cl) (CIPc cl) (TMsch cl))
    (hFz : ∀ cl, tmFreezeLawH (GF := GF) (hG := hG) cl (TMsc cl) (CIPc cl) (TMsch cl))
    (hOb : ∀ cl, tmObsLaw (GF := GF) cl (TMsc cl))
    (row : SnapshotRow (GF := GF)) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) (selCrLink γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo CIPc Tripc
      (crHookAt Tripc (qo.getD (1 : Qp).half)) (TMsc := TMsc) (TMsch := TMsch)
      (be := row.be) (Chan := fun γ w => { srvApi.srvChan γ w with loan := true }) :=
  let prs := fun (γr : ReadNames) (_ : Nat) ls => W.P γr γr.raft.raft.boot.length ls
  EtcdServer.applyAll.wp_proofBatchLinkTicket true _ prs (some L) (TMsch := TMsch) hmono hrm EtcdServer.wp_applySnapshot
    (fun γn q => EtcdServer.applyEntries.wp_proofBatchLinkTicket _ _ prs raftpb.Entry.wp_GetIndex
      (TMsch := TMsch) (ha _ (normalPrimary_live storage.BackendHooks.wp_OnPreCommitUnsafe
        consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange
        schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
        (selCrLink γil) prs qo CIPc (crHookAt Tripc (qo.getD (1 : Qp).half)) TMsc TMsch hFzD L hmono γn q hpri)))
    EtcdServer.wp_Backend EtcdServer.wp_Logger backend.wp_VerifyBackendConsistency
    (fun k0 => EtcdServer.snapshotIfNeededAndCompactRaftLog.wp_proofBatchLink _ (fun γr ls => prs γr k0 ls) (TMsch := TMsch)
      EtcdServer.wp_shouldSnapshotToDisk EtcdServer.wp_shouldSnapshotToMemory
      (EtcdServer.snapshot.wp_proofLink _ (fun γr ls => prs γr k0 ls) (fun γ γr lw => (entryOpsSelCr γil qo W).move γ γr k0 lw)
        EtcdServer.wp_Logger EtcdServer.wp_MemberID types.ID.wp_String EtcdServer.wp_KV mvcc.api.mvccApi_shapes_law
        MemoryStorage.wp_CreateSnapshot errors.wp_Is consistentIndex.wp_ConsistentIndex
        wp_verifyConsistentIndexIsLatest raftpb.SnapshotMetadata.wp_GetIndex zap.Logger.wp_Info
        zap.wp_Uint64 zap.wp_String zap.wp_Bool
        storage.BackendHooks.wp_OnPreCommitUnsafe
        consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange
        schema.bucket.wp_ID schema.bucket.wp_Name
        schema.bucket.wp_IsSafeRangeBucket
        srvTermPos_of_cluster_holds qo CIPc (crHookAt Tripc (qo.getD (1 : Qp).half)) TMsc
        hCP hFzD (Chan := fun γ w => { srvApi.srvChan γ w with loan := true }))
      EtcdServer.wp_compactRaftLog)
    raftpb.Message.wp_GetTerm EtcdServer.wp_createMergedSnapshotMessage EtcdServer.wp_sendMergedSnap
    raftpb.Message.wp_GetTo EtcdServer.wp_ReportSnapshot mvcc.api.mvccApi_shapes_law
    mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds
    mvcc.api.mvccApi_mvccImage_snapshot_law_holds mvcc.api.mvccApi_mvccBackend_join_law_holds
    mvcc.api.mvccApi_mvccBackend_excl_law_holds backend.backend.wp_Snapshot
    storage.BackendHooks.wp_OnPreCommitUnsafe
    consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange
    schema.bucket.wp_ID schema.bucket.wp_Name
    schema.bucket.wp_IsSafeRangeBucket wp_IsEmptySnap consistentIndex.wp_SetRaftTerm
    hCP hFz hOb row

/-- Fresh startup uses the zero-or-published guard on the saved index to freeze the batch. -/
theorem EtcdServer.wp_batchCrFresh [HasExt reflectExt] (γil g lw : GName) (qo : Option Qp)
    (r : Option Nat) (IrB : backend.BNames → IProp GF) (QB : backend.BNames → w64 → IProp GF)
    (L : SrvLent GF) (hmono : SrvLent.monoOpt (some L)) (hrm : SrvLent.rmOptT (fun cl => freshClaimRow cl r lw IrB QB) (some L))
    (hQ : ∀ γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB γ a ==∗ QB γ b))
    (row : SnapshotRow (GF := GF)) (hpri : PrimaryLaw L) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedFreshAt g lw) (freshCITriple lw)
      (crHookAt (freshCITriple lw) (qo.getD (1 : Qp).half)) (TMsc := fun cl => freshClaimRow cl r lw IrB QB)
      (be := row.be) (Chan := fun γ w => { srvApi.srvChan γ w with loan := true }) :=
  EtcdServer.wp_batchCr γil qo savedWriterPr (TMsch := fun cl _ => freshClaimRow cl r lw IrB QB) L hmono hrm hpri
    (EtcdServer.wp_applyCrFresh γil g lw qo savedWriterPr r IrB QB) (ciSavedFreshAt_srvCIP g lw)
    (fun cl => tmFreezeDLawH_of (freezeAtD_freshClaimRow cl r lw g IrB QB hQ))
    (fun cl => tmFreezeLawH_of (freezeAt_freshClaimRow cl r lw g IrB QB hQ))
    (fun cl => freshClaimRow_obs cl r lw IrB QB) row

/-- On restart the saved certificate provides both freeze laws. -/
theorem EtcdServer.wp_batchCrRestart [HasExt reflectExt] (γil g lw : GName) (qo : Option Qp)
    (r : Option Nat) (IrB : backend.BNames → IProp GF) (QB : backend.BNames → w64 → IProp GF)
    (L : SrvLent GF) (hmono : SrvLent.monoOpt (some L)) (hrm : SrvLent.rmOptT (fun cl => rtClaimRow cl r lw IrB QB) (some L))
    (hQ : ∀ γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB γ a ==∗ QB γ b))
    (row : SnapshotRow (GF := GF)) (hpri : PrimaryLaw L) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedAt g) srvCITriple
      (crHookAt srvCITriple (qo.getD (1 : Qp).half)) (TMsc := fun cl => rtClaimRow cl r lw IrB QB)
      (be := row.be) (Chan := fun γ w => { srvApi.srvChan γ w with loan := true }) :=
  EtcdServer.wp_batchCr γil qo savedWriterPr (TMsch := fun cl _ => rtClaimRow cl r lw IrB QB) L hmono hrm hpri
    (EtcdServer.wp_applyCrRestart γil g lw qo savedWriterPr r IrB QB (TMsch := fun cl _ => rtClaimRow cl r lw IrB QB))
    (by intros; unfold ciSavedAt; iintro ⟨H, -⟩; iexact H)
    (fun cl => tmFreezeDLawH_of (rtClaimRow_freezeD cl r lw IrB QB g hQ))
    (fun cl => tmFreezeLawH_of (rtClaimRow_freeze cl r lw IrB QB g hQ))
    (fun cl => rtClaimRow_obs cl r lw IrB QB) row

/-- (ledger "Amendment D1 held family, layer 2: the restart instance") **The restart's batch at the held family**:
`wp_batchCrRestart` with the server view's held lock at `heldClaimRow (rtMeta cl r) lw IrB QB` (the selected
writer's, `WriterIncomingHooks`): the floor raise at it an argument, both freeze laws codex-1's
(`rtClaimRow_freezeDH`/`rtClaimRow_freezeH`, `WriterFreezeLawsLinked`). -/
theorem EtcdServer.wp_batchCrRestartH [HasExt reflectExt] (γil g lw : GName) (qo : Option Qp)
    (r : Option Nat) (IrB : backend.BNames → IProp GF) (QB : backend.BNames → w64 → IProp GF)
    (L : SrvLent GF) (hmono : SrvLent.monoOpt (some L))
    (hrm : SrvLent.rmOptTH (fun cl => rtClaimRow cl r lw IrB QB) (fun cl => heldClaimRow (rtMeta cl r) lw IrB QB) (some L))
    (hQ : ∀ γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB γ a ==∗ QB γ b))
    (row : SnapshotRow (GF := GF)) (hpri : PrimaryLaw L) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedAt g) srvCITriple
      (crHookAt srvCITriple (qo.getD (1 : Qp).half)) (TMsc := fun cl => rtClaimRow cl r lw IrB QB)
      (TMsch := fun cl => heldClaimRow (rtMeta cl r) lw IrB QB)
      (be := row.be) (Chan := fun γ w => { srvApi.srvChan γ w with loan := true }) :=
  EtcdServer.wp_batchCr γil qo savedWriterPr (TMsch := fun cl => heldClaimRow (rtMeta cl r) lw IrB QB) L hmono hrm hpri
    (EtcdServer.wp_applyCrRestart γil g lw qo savedWriterPr r IrB QB
      (TMsch := fun cl => heldClaimRow (rtMeta cl r) lw IrB QB))
    (by intros; unfold ciSavedAt; iintro ⟨H, -⟩; iexact H)
    (fun cl => rtClaimRow_freezeDH cl r lw g IrB QB hQ) (fun cl => rtClaimRow_freezeH cl r lw g IrB QB hQ)
    (fun cl => rtClaimRow_obs cl r lw IrB QB) row

end linked
end EtcdGrove
end Perennial

/- I-L. (codex-1, #92 7685166949; checked on `36ca3de8324`, `/shared/tmp/zeldovich-proving-3/hloan-codex1/StageNames.lean`)
**The installed writer selected at the Stage 1 names**: the link and the raw-map predicate chosen on the same `ReadNames`
(`stageLink`, `stagePr`): at `stageNames` (no lease, no auth) the installed writer's (`writerLink`, `srvPr`,
`installedSelection`; the definitions in the defs module `WriterStage`), elsewhere the server's default, where the default proof applies. The writer's `hNormal` is then
`specOnStage` (`ApplyNormalF.lean`: `specOn` with `stageNames γr`), and the mode restriction stays out of the generic
apply, applyEntries and applyAll proofs (`selectedBatch`). -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvClaimSaved
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterCompact
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SaveRtCert
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackendLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaSnapLaw
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPrNoGrant
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterBatchLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterNormalLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterStage
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvPrI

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

/-- The actual post-lock hook returned during server startup supplies
the hook used by crContract, at the same batch and apply-thread share. -/
theorem EtcdServer.wp_compactionPostLock (g : GName) (q : Qp)
    (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF)
    (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName)
    (hTM : ∀ mm, TM mm ⊢ batchWrites lw γ.ph.q γ.ph.m0.1 ∗ (batchWrites lw γ.ph.q γ.ph.m0.1 -∗ TM mm)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerCI s γ ci cl TRow.triv (crLink γr lw k0 γil) (fun _ _ => ciSaved g cl γ) }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"getTxPostLockInsideApplyHook"))
        (Val #()))
    {{ (fn : GoFunc), RET #fn; ⌜fn ≠ func.nil⌝ ∗ crHookAt srvCITriple q γ ci cl TM lw #fn }} := by
  iintro %Φ ⟨#Hpkg,#Hci⟩ HΦ
  iapply (wp_postlock_savedQ_ci g q consistentIndex.wp_ConsistentApplyingIndex
    consistentIndex.wp_UnsafeConsistentIndex consistentIndex.wp_SetConsistentIndex
    s γ ci cl TM (crLink γr lw k0 γil) lw
    (crMoveK γ lw γr k0 γil) (crStepHook γ γr lw k0 γil)) $$ [$Hpkg $Hci]
  iintro !> %fn ⟨%hne,#Hhook⟩
  iapply HΦ
  isplitr; · ipureintro; exact hne
  iunfold crHookAt
  isplitr
  · rw [show hookAt (GF := GF) (srvCITriple cl) q γ ci cl TM lw #fn = savedHookQ q γ ci cl TM lw #fn from rfl]
    iexact Hhook
  ipureintro; exact hTM

/-- I-L (zeldovich-4, D1b item 2). **`stageOpsOpt` over the writer's raw-map predicate `Pw`**: at the Stage 1 names the
writer's operations at `Pw` (`hW`), elsewhere the server's (`EntryLinkOps.srvOpt`). -/
theorem stageOpsW (γil : GName) (qo : Option Qp)
    (Pw : ReadNames → GName → GMap GoString backend.BktData → IProp GF) {loan : Bool}
    (hW : EntryLinkOps (GF := GF)
      (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => Pw γr ls) qo loan) :
    EntryLinkOps (GF := GF) (stageLink γil) (stagePrW Pw) qo loan where
  move γ γr k0 lw := by
    unfold stageLink
    split
    · exact hW.move γ γr k0 lw
    · exact (EntryLinkOps.srvOpt qo loan).move γ γr k0 lw
  advance γ γr k0 lw := by
    unfold stageLink
    split
    · exact hW.advance γ γr k0 lw
    · exact (EntryLinkOps.srvOpt qo loan).advance γ γr k0 lw
  skip γ s i γr lw E k0 := by
    unfold stageLink
    split
    · exact hW.skip γ s i γr lw E k0
    · exact (EntryLinkOps.srvOpt qo loan).skip γ s i γr lw E k0
  close γ TM γr lw E k0 := by
    unfold stageLink stagePrW
    by_cases h : stageNames γr
    · rw [ite_eq_left h, ite_eq_left h]
      exact hW.close γ TM γr lw E k0
    · rw [ite_eq_right h, ite_eq_right h]
      exact (EntryLinkOps.srvOpt qo loan).close γ TM γr lw E k0

/-- I-L (zeldovich-4, the qo port). `stageOps` at any share `qo` of `cur`: `stageOpsW` at `srvPr`. -/
theorem stageOpsOpt (γil : GName) (qo : Option Qp) : EntryLinkOps (GF := GF) (stageLink γil) stagePr qo :=
  stageOpsW γil qo _ (writerEntryOpsBootOpt γil qo)

theorem stageOps (γil : GName) : EntryLinkOps (GF := GF) (stageLink γil) stagePr :=
  stageOpsOpt γil none

/-- I-L (zeldovich-4, D1b item 2). **`selectedNormalOpt` over the writer's raw-map predicate `Pw`**. -/
theorem selectedNormalW (γil : GName) (qo : Option Qp)
    (Pw : ReadNames → GName → GMap GoString backend.BktData → IProp GF)
    (hd : EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG) (qo := qo))
    (hw : EtcdServer.applyEntryNormal.specOnStage (GF := GF) (hG := hG)
      (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => Pw γr ls) qo) :
    EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG) (stageLink γil) (stagePrW Pw) qo := by
  intro s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hm hrt hb
  by_cases h : stageNames γr
  · simp only [stageLink, stagePrW, ite_eq_left h]
    exact hw s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hm hrt hb h trivial
  · simp only [stageLink, stagePrW, ite_eq_right h]
    exact hd s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hm hrt hb

/-- I-L (zeldovich-4, the qo port). `selectedNormal` at any share `qo` of `cur`: `selectedNormalW` at `srvPr`. -/
theorem selectedNormalOpt (γil : GName) (qo : Option Qp)
    (hd : EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG) (qo := qo))
    (hw : EtcdServer.applyEntryNormal.specOnStage (GF := GF) (hG := hG)
      (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => srvPr γr γr.raft.raft.boot.length ls) qo) :
    EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG) (stageLink γil) stagePr qo :=
  selectedNormalW γil qo _ hd hw

theorem selectedNormal (γil : GName)
    (hd : EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG))
    (hw : EtcdServer.applyEntryNormal.specOnStage (GF := GF) (hG := hG)
      (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => srvPr γr γr.raft.raft.boot.length ls)) :
    EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG) (stageLink γil) stagePr :=
  selectedNormalOpt γil none hd hw

/-- I-L (zeldovich-4, D1b item 2). **`wp_applySelectedOpt` over the writer's raw-map predicate `Pw`**, its writer
operations at `Pw` (`hW`). -/
theorem EtcdServer.wp_applySelectedW [HasExt reflectExt] (γil : GName) (qo : Option Qp)
    (Pw : ReadNames → GName → GMap GoString backend.BktData → IProp GF)
    (hW : EntryLinkOps (GF := GF)
      (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => Pw γr ls) qo)
    (hNormal : EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG)
      (stageLink γil) (stagePrW Pw) qo) :
    EtcdServer.apply.spec (GF := GF) (hG := hG)
      (stageLink γil) (stagePrW Pw) qo :=
  EtcdServer.apply.wp_proofAt _ _ (stageOpsW γil qo Pw hW)
    zap.Logger.wp_Debug zap.wp_Int' zap.wp_Uint64 zap.wp_Stringer consistentIndex.wp_ConsistentIndex
    consistentIndex.wp_SetConsistentApplyingIndex consistentIndex.wp_SetConsistentIndex
    raftpb.Entry.wp_GetIndex raftpb.Entry.wp_GetTerm raftpb.Entry.wp_GetType hNormal
    EtcdServer.wp_setAppliedIndex EtcdServer.wp_setTerm pbutil.wp_MustUnmarshalMessage
    EtcdServer.wp_applyConfChange raftpb.ConfChange.wp_GetId membership.RaftCluster.wp_Members
    mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds

/-- I-L (zeldovich-4, the qo port). `wp_applySelected` at any share `qo` of `cur`: `wp_applySelectedW` at `srvPr`. -/
theorem EtcdServer.wp_applySelectedOpt [HasExt reflectExt] (γil : GName) (qo : Option Qp)
    (hNormal : EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG)
      (stageLink γil) stagePr qo) :
    EtcdServer.apply.spec (GF := GF) (hG := hG)
      (stageLink γil) stagePr qo :=
  EtcdServer.wp_applySelectedW γil qo _ (writerEntryOpsBootOpt γil qo) hNormal
theorem EtcdServer.wp_applySelected [HasExt reflectExt] (γil : GName)
    (hNormal : EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG)
      (stageLink γil) stagePr) :
    EtcdServer.apply.spec (GF := GF) (hG := hG)
      (stageLink γil) stagePr :=
  EtcdServer.wp_applySelectedOpt γil none hNormal

/-- The ordinary batch without a registered timer. -/
abbrev SnapshotRow.ordinary : SnapshotRow (GF := GF) :=
  SnapshotRow.physical mvcc.api.mvccApi_persistent_law_holds
      mvcc.api.mvccApi_mvccImage_snapshot_law_holds mvcc.api.mvccApi_mvccBackend_join_law_holds
      mvcc.api.mvccApi_mvccBackend_excl_law_holds backend.backend.wp_Snapshot

/-- I-L (zeldovich-4, the qo port). `wp_selectedBatchAt` at any share `qo` of `cur`. -/
theorem EtcdServer.wp_selectedBatchAtOpt [HasExt reflectExt] (γil : GName)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF) (L : SrvLent GF) {Inst : SrvStore GF → Prop} (hok : L.startOkI Inst) (qo : Option Qp)
    (ha : EtcdServer.apply.spec (GF := GF) (hG := hG) (stageLink γil) prs qo)
    (row : SnapshotRow (GF := GF) := SnapshotRow.ordinary) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) (stageLink γil) prs qo (be := row.be) :=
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
        srvTermPos_of_cluster_holds qo) EtcdServer.wp_compactRaftLog)
    raftpb.Message.wp_GetTerm EtcdServer.wp_createMergedSnapshotMessage EtcdServer.wp_sendMergedSnap
    raftpb.Message.wp_GetTo EtcdServer.wp_ReportSnapshot mvcc.api.mvccApi_shapes_law
    mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds
    mvcc.api.mvccApi_mvccImage_snapshot_law_holds mvcc.api.mvccApi_mvccBackend_join_law_holds
    mvcc.api.mvccApi_mvccBackend_excl_law_holds backend.backend.wp_Snapshot
    storage.BackendHooks.wp_OnPreCommitUnsafe
    consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange
    schema.bucket.wp_ID schema.bucket.wp_Name
    schema.bucket.wp_IsSafeRangeBucket wp_IsEmptySnap consistentIndex.wp_SetRaftTerm (row := row)
theorem EtcdServer.wp_selectedBatchAt [HasExt reflectExt] (γil : GName)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF) (L : SrvLent GF) {Inst : SrvStore GF → Prop} (hok : L.startOkI Inst)
    (ha : EtcdServer.apply.spec (GF := GF) (hG := hG) (stageLink γil) prs) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) (stageLink γil) prs :=
  EtcdServer.wp_selectedBatchAtOpt γil prs L hok none ha

theorem selectedBatch [HasExt reflectExt] (γil : GName) (L : SrvLent GF) {Inst : SrvStore GF → Prop} (hok : L.startOkI Inst)
    (hw : EtcdServer.applyEntryNormal.specOnStage (GF := GF) (hG := hG)
      (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => srvPr γr γr.raft.raft.boot.length ls)) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) (stageLink γil) stagePr :=
  EtcdServer.wp_selectedBatchAt γil _ L hok (EtcdServer.wp_applySelected γil (selectedNormal γil (EtcdServer.applyEntryNormal.spec_on EtcdServer.wp_applyEntryNormal) hw))

/-- I-L (zeldovich-4, codex-1 #92 7688980714). **`selectedBatch` with its writer input discharged**: the installed
writer's `hNormal` at the Stage 1 names is `EtcdServer.wp_applyEntryNormalWriterBoot` (`WriterNormalLinked`); no
assumed `hNormal` remains. -/
theorem selectedBatchW [HasExt reflectExt] (γil : GName) (L : SrvLent GF) {Inst : SrvStore GF → Prop} (hok : L.startOkI Inst) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) (stageLink γil) stagePr :=
  selectedBatch γil L hok (EtcdServer.wp_applyEntryNormalWriterBoot γil)


/-- I-L (zeldovich-4, D1b item 2). **`selectedBatchQ` over the writer's raw-map predicate `Pw`**: its writer inputs at
`Pw`, the link operations (`hW`) and the normal-entry handler (`hw`). -/
theorem selectedBatchQW [HasExt reflectExt] (γil : GName) (L : SrvLent GF) {Inst : SrvStore GF → Prop} (hok : L.startOkI Inst) (qo : Option Qp)
    (Pw : ReadNames → GName → GMap GoString backend.BktData → IProp GF)
    (hW : EntryLinkOps (GF := GF)
      (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => Pw γr ls) qo)
    (hw : EtcdServer.applyEntryNormal.specOnStage (GF := GF) (hG := hG)
      (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => Pw γr ls) qo)
    (row : SnapshotRow (GF := GF) := SnapshotRow.ordinary) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) (stageLink γil) (stagePrW Pw) qo (be := row.be) :=
  EtcdServer.wp_selectedBatchAtOpt γil _ L hok qo (EtcdServer.wp_applySelectedW γil qo Pw hW (selectedNormalW γil qo Pw
    (EtcdServer.applyEntryNormal.spec_on (EtcdServer.applyEntryNormal.wp_proof raftpb.Entry.wp_GetIndex
      raftpb.Entry.wp_GetTerm consistentIndex.wp_ConsistentIndex consistentIndex.wp_SetConsistentIndex
      notify.Notifier.wp_Notify EtcdServer.wp_isLeader config.ServerConfig.wp_ElectionTimeout apply.wp_Apply
      apply.uberApplier.wp_Apply errors.wp_Is v3alarm.AlarmStore.wp_Get EtcdServer.wp_Logger zap.wp_String
      zap.wp_Int64 zap.wp_Error go_humanize.wp_Bytes zap.Logger.wp_Warn EtcdServer.wp_GoAttach EtcdServer.wp_MemberID
      mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds server_query_entry_on qo)) hw)) (row := row)

/-- I-L (zeldovich-4, the qo port; codex-1 #92 7689827936). **`selectedBatch` at any share `qo` of `cur`**: the batch's
apply, applyEntries and applyAll proofs, the snapshot's, the server's `applyEntryNormal` (`wp_proof` at `qo`) and the
writer's `hw`, all at `applyThreadOpt γ qo` (`selectedBatchQW` at `srvPr`). -/
theorem selectedBatchQ [HasExt reflectExt] (γil : GName) (L : SrvLent GF) {Inst : SrvStore GF → Prop} (hok : L.startOkI Inst) (qo : Option Qp)
    (hw : EtcdServer.applyEntryNormal.specOnStage (GF := GF) (hG := hG)
      (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => srvPr γr γr.raft.raft.boot.length ls) qo)
    (row : SnapshotRow (GF := GF) := SnapshotRow.ordinary) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) (stageLink γil) stagePr qo (be := row.be) :=
  selectedBatchQW γil L hok qo _ (writerEntryOpsBootOpt γil qo) hw (row := row)

/-- I-L (zeldovich-4, the qo port; codex-1 #92 7689827936). **The selected batch at a quarter of `cur`, with no
`hNormal`**: `selectedBatchQ` at `some ¼`, the writer's input `wp_applyEntryNormalWriterBootOpt`. -/
theorem selectedBatchWQ [HasExt reflectExt] (γil : GName) (L : SrvLent GF) {Inst : SrvStore GF → Prop} (hok : L.startOkI Inst)
    (row : SnapshotRow (GF := GF) := SnapshotRow.ordinary) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) (stageLink γil) stagePr (some (1 : Qp).half.half) (be := row.be) :=
  selectedBatchQ γil L hok (some (1 : Qp).half.half)
    (EtcdServer.wp_applyEntryNormalWriterBootOpt γil (some (1 : Qp).half.half)) (row := row)

theorem selectedSnap (γil : GName) (γr : ReadNames) (k0 : Nat) (lw : GName) :
    SnapLink (GF := GF) γr lw (stageLink γil γr k0 lw) := by
  unfold stageLink
  split
  · exact snapLink_writer γr lw γr.raft.raft.boot.length γil
  · exact snapLink_srvLink γr lw

/-- I-L (zeldovich-4, the qo port's snapshot arm; codex-1 #92 7691049321, 7691344115). **`applyAll`'s crash snapshot arm
at the selected link and any share `qo` of `cur`**, over the crash arm of `applySnapshot` at the same share (`hASnap`:
codex-1's selected producer, to be instantiated at `some ¼` through `wp_ci_swapLive_au`) and the same raw-map
predicate `prs` (codex-1 #92 7691601600: the outer `prs` transport); the other callees `wp_applyAllSnapLink`'s. -/
theorem selectedSnapQ [HasExt reflectExt] (γil : GName) (L : SrvLent GF) {Inst : SrvStore GF → Prop} (hLA : L.memOkSI Inst)
    {qo : Option Qp} {prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF}
    (hASnap : EtcdServer.applySnapshot.specSnapM (GF := GF) (hG := hG) (some L) (stageLink γil) qo prs Inst) :
    EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L) (stageLink γil) prs qo :=
  EtcdServer.applyAll.wp_proofSnapCrash (stageLink γil) L hLA hASnap EtcdServer.wp_applyEntries.2 EtcdServer.wp_Backend EtcdServer.wp_Logger backend.wp_VerifyBackendConsistency EtcdServer.wp_snapshotIfNeededAndCompactRaftLog.2 raftpb.Message.wp_GetTerm (EtcdServer.createMergedSnapshotMessage.caughtUp_of_spec EtcdServer.wp_createMergedSnapshotMessage) EtcdServer.wp_sendMergedSnap raftpb.Message.wp_GetTo EtcdServer.wp_ReportSnapshot mvcc.api.mvccApi_shapes_law mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds mvcc.api.mvccApi_mvccImage_snapshot_law_holds mvcc.api.mvccApi_mvccBackend_join_law_holds mvcc.api.mvccApi_mvccBackend_excl_law_holds backend.backend.wp_Snapshot storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket wp_IsEmptySnap consistentIndex.wp_SetRaftTerm

open Iris.ProofMode Iris.Std in
/-- I-L. Create the replacement lock and supply MVCC's updates at the same fresh generation.
The selected arm uses the read mode retained from startup. Other names use the original
metadata reader. The replacement's physical names preserve π0.ls independently of γB.
(zeldovich-4, D1b item 2: over the writer's raw-map predicate `Pw`, its lessor deletes with no grant at `Pw`
(`hupd`).) -/
theorem stagePrW_snapCreate (Pw : ReadNames → GName → GMap GoString backend.BktData → IProp GF)
    (hupd : ∀ (γr : ReadNames) (ls : GName), γr.raft.pre = [] → γr.kv.lg = false →
      kvInv (GF := GF) γr.raft γr.kv ∗ srvRaftLogInv γr.raft ⊢ mvcc.rbUpdAll (Pw γr ls))
    (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys)
    (P : backend.BParams) (D : backend.Data) (W : IProp GF) (hm : metaIs D π0.m0)
    (hr : metaRaftTermOf D = π0.rk0) (hP : ciKeys P) (hrs : π0.rs = γA.ci.rs)
    (hrd : stageNames γr → γA.rd = true) (Lk : TLink GF)
    (s ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames)
    (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF) :
    let cl := γr.raft.raft.cl
    let Pr := stagePrW (GF := GF) Pw γr k0 π0.ls
    srvMetaSnap cl γA ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
    isServerM s γA ci TM E ρ γr (Lk := Lk) (PrW := stagePrW Pw γr k0 γA.ph.ls) ⊢
    mvcc.rbUpdAll Pr ∗
    ((⌜π0.m0.1 = W64 0⌝ ∨ □ srvCIPair cl π0.m0.1 π0.m0.2) -∗
      token π0.pend -∗ ghostVar π0.mt (1 : Qp).half π0.m0.1 -∗
      dghostVar π0.ck (DFrac.own 1) (claimOfP P D) -∗ W -∗
      (∀ γB : backend.BNames, Ir γB) -∗ (∀ γB : backend.BNames, Q γB π0.m0.1) -∗
      srvLockQ π0.q π0.m0.1 -∗
      ∀ γB : backend.BNames, backend.hkOwn γB (backend.hkData P D) ∗ backend.hkcOwn γB (backend.hkData P D) ∗
          backend.bFresh γB ={⊤}=∗
        W ∗ batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB P (Ir γB) (Q γB)) ∗
        snapOpenKR cl γA π0 P D Ir Q (fun _ => Pr) γB ∗
        backend.hkcLaw γB P W (batchLockInv (γA.withPh (futPhys π0 γB))
          (metaTMR cl (futPhys π0 γB) γB P (Ir γB) (Q γB)))) := by
  iintro ⟨#Hplain, #Hpkg, #Hsrv⟩
  iunfold isServerM at Hsrv
  icases Hsrv with ⟨-, #HCI, -, -, #Hat, -⟩
  iunfold isServerCI at HCI
  icases HCI with ⟨-, -, #Hinv, -⟩
  isplitr
  · unfold stagePrW
    split
    · rename_i h
      iunfold srvAtomicsM at Hat
      icases Hat with ⟨-, -, #Hkvi⟩
      ihave #Hparts : srvKVInvs E γr $$ []
      · iapply srvKVInvsM_true; iexact Hkvi
      iunfold srvKVInvs at Hparts
      icases Hparts with ⟨#Hkv, -, #Hlog, -⟩
      ihave #Hlog' := Hlog
      iunfold srvRaftLogInv at Hlog'
      icases Hlog' with ⟨-, -, -, -, %hp, -⟩
      iapply hupd γr π0.ls hp (by simp [h.1]) $$ [$Hkv $Hlog]
    · iapply mvcc.rbUpdAll_true
  iintro #Hpair
  iapply snap_createR (Rw := TRow.triv) γr.raft.raft.cl γA π0 P D W hm hr hP hrs Lk Ir Q
    (fun _ => stagePrW Pw γr k0 π0.ls) $$ [] Hpair Hinv
  by_cases hs : stageNames γr
  · have hMS : bootstrapBackend.metaSnap.lawAt (GF := GF) true :=
      bootstrapBackend.metaSnap_rdTrue backend.backend.wp_ReadTx backend.readTx.wp_RLock
        backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
        (backend.readTx.UnsafeRange.wp_proofBL backend.baseReadTx.wp_UnsafeRange)
        schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
    iapply bootstrapBackend.metaSnap.rowsAt hMS γr.raft.raft.cl γA (hrd hs) Lk
      (stagePrW Pw γr k0 π0.ls) $$ [$Hinv $Hpkg]
  · simp only [stagePrW, ite_eq_right hs]
    iunfold srvMetaSnap at Hplain
    iexact Hplain

open Iris.ProofMode in
/-- At the selected writer, a lease grant contradicts the startup guard. At all other names the
writer is trivial. Both cases give the restored lessor its update at any new backend name. (zeldovich-4, D1b item 2:
at any writer raw-map predicate `Pw`.) -/
theorem stagePrW_leaseUpdate (Pw : ReadNames → GName → GMap GoString backend.BktData → IProp GF)
    (γr : ReadNames) (k0 : Nat) (γl : GName) :
    lease.lessorGuard (GF := GF) γl (srvGrantGuard γr.kv.lg γr.kv.au) ⊢
    □ (∀ (ls : GName) (id : w64) (r r' : GMap GoString backend.BktData),
      lease.leaseGranted γl id -∗ backend.rbUpdS (stagePrW Pw γr k0 ls) (· = go!"lease") r r') := by
  iintro #Hguard !> %ls %id %r %r' #Hgr
  unfold stagePrW
  split
  · rename_i h
    have hlg : γr.kv.lg = false := by simp [h.1]
    rw [hlg]
    iapply rbUpdS_of_granted_noGrant γl γr.kv.au id $$ [$Hguard $Hgr]
  · iapply backend.rbUpdS_true


/-- `stagePrW_snapCreate` at `srvPr` (`srvPr_rbUpdAll_noGrant`). -/
theorem stagePr_snapCreate (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys)
    (P : backend.BParams) (D : backend.Data) (W : IProp GF) (hm : metaIs D π0.m0)
    (hr : metaRaftTermOf D = π0.rk0) (hP : ciKeys P) (hrs : π0.rs = γA.ci.rs)
    (hrd : stageNames γr → γA.rd = true) (Lk : TLink GF)
    (s ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames)
    (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF) :
    let cl := γr.raft.raft.cl
    let Pr := stagePr (GF := GF) γr k0 π0.ls
    srvMetaSnap cl γA ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
    isServerM s γA ci TM E ρ γr (Lk := Lk) (PrW := stagePr γr k0 γA.ph.ls) ⊢
    mvcc.rbUpdAll Pr ∗
    ((⌜π0.m0.1 = W64 0⌝ ∨ □ srvCIPair cl π0.m0.1 π0.m0.2) -∗
      token π0.pend -∗ ghostVar π0.mt (1 : Qp).half π0.m0.1 -∗
      dghostVar π0.ck (DFrac.own 1) (claimOfP P D) -∗ W -∗
      (∀ γB : backend.BNames, Ir γB) -∗ (∀ γB : backend.BNames, Q γB π0.m0.1) -∗
      srvLockQ π0.q π0.m0.1 -∗
      ∀ γB : backend.BNames, backend.hkOwn γB (backend.hkData P D) ∗ backend.hkcOwn γB (backend.hkData P D) ∗
          backend.bFresh γB ={⊤}=∗
        W ∗ batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB P (Ir γB) (Q γB)) ∗
        snapOpenKR cl γA π0 P D Ir Q (fun _ => Pr) γB ∗
        backend.hkcLaw γB P W (batchLockInv (γA.withPh (futPhys π0 γB))
          (metaTMR cl (futPhys π0 γB) γB P (Ir γB) (Q γB)))) :=
  stagePrW_snapCreate (fun γr ls => srvPr γr γr.raft.raft.boot.length ls)
    (fun γr ls hp hlg => srvPr_rbUpdAll_noGrant γr _ ls hp hlg)
    γr k0 γA π0 P D W hm hr hP hrs hrd Lk s ci TM E ρ Ir Q

/-- `stagePrW_leaseUpdate` at `srvPr`. -/
theorem stagePr_leaseUpdate (γr : ReadNames) (k0 : Nat) (γl : GName) :
    lease.lessorGuard (GF := GF) γl (srvGrantGuard γr.kv.lg γr.kv.au) ⊢
    □ (∀ (ls : GName) (id : w64) (r r' : GMap GoString backend.BktData),
      lease.leaseGranted γl id -∗ backend.rbUpdS (stagePr γr k0 ls) (· = go!"lease") r r') :=
  stagePrW_leaseUpdate (fun γr ls => srvPr γr γr.raft.raft.boot.length ls) γr k0 γl

/-- I-L. `selectedSnapQ` at the selected batch's instance (`selectedBatchWQ`'s): the link `stageLink γil`, the raw-map
predicate `stagePr`, a quarter of `cur`. -/
theorem selectedSnapWQ [HasExt reflectExt] (γil : GName) (L : SrvLent GF) {Inst : SrvStore GF → Prop} (hLA : L.memOkSI Inst)
    (hASnap : EtcdServer.applySnapshot.specSnapM (GF := GF) (hG := hG) (some L) (stageLink γil)
      (some (1 : Qp).half.half) stagePr Inst) :
    EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L) (stageLink γil) stagePr (some (1 : Qp).half.half) :=
  selectedSnapQ γil L hLA hASnap

/-- I-L. The default share: `selectedSnapQ` at `none` over the linked crash arm is `wp_applyAllSnapLink` at the
selected link. -/
example (γil : GName) (L : SrvLent GF) (hLA : L.memOkS) :
    EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L) (stageLink γil) :=
  selectedSnapQ γil L hLA (EtcdServer.wp_applySnapshotSnapLink (stageLink γil) (selectedSnap γil) L)

end linked

/-! ### The saved restart's raw-map predicate (zeldovich-4, D1b item 2)

`stagePrI` (`SrvPrI`: `srvPrI` at the Stage 1 names, the saved restart's `PrW`) is `stagePrW` at `srvPrI`
(`stagePrI_eq_W`). The snapshot's create and the lessor's update hold at it (`srvPrI_rbUpdAll_noGrant`), the crash
snapshot arm is `selectedSnapQ`'s; the batch is `selectedBatchQW` at `srvPrI`, with the writer's two inputs at `srvPrI`
(its `EntryLinkOps` and `applyEntryNormal.specOnStage`) as premises: they have no proof at `srvPrI` yet. -/
section savedRestart
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

open etcd_dist.Skel
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

open go_etcd_io.etcd.api.v3

/-- `stagePrI` is `stagePrW` at `srvPrI` (at `γr.raft.raft.boot.length`). -/
theorem stagePrI_eq_W :
    stagePrI (GF := GF) = stagePrW (fun γr ls => srvPrI γr γr.raft.raft.boot.length ls) := rfl

/-- `stagePrW_snapCreate` at `srvPrI` (`srvPrI_rbUpdAll_noGrant`). -/
theorem stagePrI_snapCreate (γr : ReadNames) (k0 : Nat) (γA : ApplyNames) (π0 : ApplyPhys)
    (P : backend.BParams) (D : backend.Data) (W : IProp GF) (hm : metaIs D π0.m0)
    (hr : metaRaftTermOf D = π0.rk0) (hP : ciKeys P) (hrs : π0.rs = γA.ci.rs)
    (hrd : stageNames γr → γA.rd = true) (Lk : TLink GF)
    (s ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames)
    (Ir : backend.BNames → IProp GF) (Q : backend.BNames → w64 → IProp GF) :
    let cl := γr.raft.raft.cl
    let Pr := stagePrI (GF := GF) γr k0 π0.ls
    srvMetaSnap cl γA ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
    isServerM s γA ci TM E ρ γr (Lk := Lk) (PrW := stagePrI γr k0 γA.ph.ls) ⊢
    mvcc.rbUpdAll Pr ∗
    ((⌜π0.m0.1 = W64 0⌝ ∨ □ srvCIPair cl π0.m0.1 π0.m0.2) -∗
      token π0.pend -∗ ghostVar π0.mt (1 : Qp).half π0.m0.1 -∗
      dghostVar π0.ck (DFrac.own 1) (claimOfP P D) -∗ W -∗
      (∀ γB : backend.BNames, Ir γB) -∗ (∀ γB : backend.BNames, Q γB π0.m0.1) -∗
      srvLockQ π0.q π0.m0.1 -∗
      ∀ γB : backend.BNames, backend.hkOwn γB (backend.hkData P D) ∗ backend.hkcOwn γB (backend.hkData P D) ∗
          backend.bFresh γB ={⊤}=∗
        W ∗ batchLockInv (γA.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB P (Ir γB) (Q γB)) ∗
        snapOpenKR cl γA π0 P D Ir Q (fun _ => Pr) γB ∗
        backend.hkcLaw γB P W (batchLockInv (γA.withPh (futPhys π0 γB))
          (metaTMR cl (futPhys π0 γB) γB P (Ir γB) (Q γB)))) :=
  stagePrW_snapCreate (fun γr ls => srvPrI γr γr.raft.raft.boot.length ls)
    (fun γr ls hp hlg => srvPrI_rbUpdAll_noGrant γr _ ls hp hlg)
    γr k0 γA π0 P D W hm hr hP hrs hrd Lk s ci TM E ρ Ir Q

/-- `stagePrW_leaseUpdate` at `srvPrI`. -/
theorem stagePrI_leaseUpdate (γr : ReadNames) (k0 : Nat) (γl : GName) :
    lease.lessorGuard (GF := GF) γl (srvGrantGuard γr.kv.lg γr.kv.au) ⊢
    □ (∀ (ls : GName) (id : w64) (r r' : GMap GoString backend.BktData),
      lease.leaseGranted γl id -∗ backend.rbUpdS (stagePrI γr k0 ls) (· = go!"lease") r r') :=
  stagePrW_leaseUpdate (fun γr ls => srvPrI γr γr.raft.raft.boot.length ls) γr k0 γl

/-- `selectedSnapWQ` at `stagePrI`: `selectedSnapQ` at the selected link, `stagePrI` and a quarter of `cur`. -/
theorem selectedSnapWQI [HasExt reflectExt] (γil : GName) (L : SrvLent GF) {Inst : SrvStore GF → Prop} (hLA : L.memOkSI Inst)
    (hASnap : EtcdServer.applySnapshot.specSnapM (GF := GF) (hG := hG) (some L) (stageLink γil)
      (some (1 : Qp).half.half) stagePrI Inst) :
    EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (some L) (stageLink γil) stagePrI (some (1 : Qp).half.half) :=
  selectedSnapQ γil L hLA hASnap

/-- `selectedBatchQW` at `srvPrI`: the selected batch at `stagePrI` and any share `qo` of `cur`, over the writer's link
operations (`hW`) and normal-entry handler (`hw`) at `srvPrI`. -/
theorem selectedBatchQI [HasExt reflectExt] (γil : GName) (L : SrvLent GF) {Inst : SrvStore GF → Prop} (hok : L.startOkI Inst) (qo : Option Qp)
    (hW : EntryLinkOps (GF := GF)
      (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => srvPrI γr γr.raft.raft.boot.length ls) qo)
    (hw : EtcdServer.applyEntryNormal.specOnStage (GF := GF) (hG := hG)
      (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => srvPrI γr γr.raft.raft.boot.length ls) qo)
    (row : SnapshotRow (GF := GF) := SnapshotRow.ordinary) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) (stageLink γil) stagePrI qo (be := row.be) :=
  selectedBatchQW γil L hok qo _ hW hw (row := row)

open Iris.ProofMode in
/-- The lower bound returned by the writer rules out the empty boot window,
even if the batch lock's witness has advanced beyond this entry. -/
theorem srvPrI_of_snoc (γr : ReadNames) (k0 : Nat) (γls : GName)
    (A : List EntryModel) (m : EntryModel) (v : GMap GoString backend.BktData) :
    monoNatLbOwn γls (A ++ [m]).length ∗ srvPr (GF := GF) γr k0 γls v ⊢ srvPrI γr k0 γls v := by
  unfold srvPr srvPrI
  iintro ⟨#Hlb, %B, #HB, Hn, %hv⟩
  ihave %hle := monoNatLbOwn_valid γls _ B.length (A ++ [m]).length $$ Hn Hlb
  iexists B
  iframe HB Hn
  ipureintro
  rcases hv with hI | ⟨hB, _⟩
  · exact hI
  simp [hB] at hle

/-- The saved restart always has an initialized image, including at prefix zero. -/
def savedWriterPr : WriterPr GF where
  P := srvPrI
  forget := srvPrI_to_srvPr
  restore := srvPrI_of_snoc

/-- Both writer obligations of the saved batch, for any current share and snapshot row. -/
theorem selectedBatchSaved [HasExt reflectExt] (γil : GName) (L : SrvLent GF) {Inst : SrvStore GF → Prop}
    (hok : L.startOkI Inst) (qo : Option Qp) (row : SnapshotRow (GF := GF) := SnapshotRow.ordinary) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) (stageLink γil) stagePrI qo (be := row.be) :=
  selectedBatchQI γil L hok qo (writerEntryOpsBootOpt γil qo savedWriterPr)
    (EtcdServer.wp_applyEntryNormalWriterBootOpt γil qo savedWriterPr) (row := row)

end savedRestart

section timer
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

open Iris.ProofMode in
/-- The installed writer's snapshot row. The slot stays available to
the timer during KV.Commit. Its phase key comes back after Snapshot. -/
abbrev SnapshotRow.live (g : GName) (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG)) :
    SnapshotRow (GF := GF) where
  own := fun γ d => mvcc.api.TimerSlot.observing γ d g
  carry := fun lw => lendRead lw false
  be := fun s E lw => iprop(srvBeOwnLentFull s E lw ∗ ∃ d : mvcc.KBReal,
    ⌜E.BkTie = srvBkTie d⌝ ∗ inv shareN (srvShare E.γ d E.γl) ∗ mvcc.api.TimerSlot.observing E.γ d g)
  view := by
    intro s E lw
    refine ⟨?_, ?_⟩
    · iintro ⟨Hbo, Hrow⟩
      icases (srvBeOwnLentFull_split s E lw).1 $$ Hbo with ⟨Hbo, Hlend⟩
      iframe Hbo Hlend Hrow
    iintro ⟨Hbo, Hlend, Hrow⟩
    isplitr [Hrow]
    · iapply (srvBeOwnLentFull_split s E lw).2 $$ [$Hbo $Hlend]
    iexact Hrow
  excl := fun γ d P => mvcc.api.TimerSlot.observing_excl γ d g P
  image := mvcc.api.TimerSlot.snapshotLive g hSnap

/-- The stopped image accepts the same observation and backend share. -/
theorem stopWith_live (g : GName) (kv : GoInterface) (γ : mvcc.api.MvccName)
    (d : mvcc.KBReal) (P : IProp GF) :
    srvApi.stopWith kv γ d P iprop(mvcc.api.TimerSlot.observing γ d g ∗
      mvcc.api.mvccBackend γ srvWindowShare (mvcc.api.etcdStorage d) P) :=
  mvcc.api.TimerSlot.stopLive g kv γ d P

open Iris.ProofMode mvcc.api

/-- The existing server row pays for the observer with its own quarter.
Keep the key separate so the swap can use the lend halves first. -/
private theorem activateKey (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (s : Loc) (A : apply.AEnv GF) (lw : GName) (M : CoPset) :
    isMvcc A.kv A.γ ∗ srvBeOwn s A lw ={M}=∗
      ∃ (d : mvcc.KBReal) (r g : GName), ⌜A.BkTie = srvBkTie d⌝ ∗
        (SnapshotRow.live g hSnap).be s A lw ∗ TimerSlot.live r ∗
        □ TimerSlot.readRule A.γ d r ∗
        □ (∀ N : CoPset, ⌜↑mvccN ⊆ N⌝ -∗ TimerSlot.live r -∗
          TimerSlot.observing A.γ d g ={N}=∗ srvShareQ A.γ d) := by
  iintro ⟨Hmv, Hbo⟩
  icases srvBeOwn_share s A $$ Hbo with ⟨Hbo, %d, %hd, #Hi, Hq⟩
  iunfold srvShareQ at Hq
  icases Hq with ⟨%Pk, Hq⟩
  imod TimerSlot.activate A.kv A.γ d Pk M $$ [$Hmv $Hq] with ⟨%r, %g, Hobs, Hr, #Hread, #Hret⟩
  imodintro
  iexists d, r, g
  isplitr; · ipureintro; exact hd
  isplitl [Hbo Hobs]
  · isplitl [Hbo]; · iexact Hbo
    iexists d; iframe Hi Hobs; ipureintro; exact hd
  iframe Hr Hread
  iintro !> %N %hn Hr Hobs
  imod Hret $$ %N %hn Hr Hobs with Hq
  imodintro; iunfold srvShareQ; iexists Pk; iexact Hq

/-- The existing server row pays for the observer with its own quarter.
The timer's permission and the row must meet again to retire the slot.
Retirement yields exactly the split that Restore uses. -/
theorem SnapshotRow.activate (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (s : Loc) (A : apply.AEnv GF) (lw : GName) (M : CoPset) :
    isMvcc A.kv A.γ ∗ srvBeOwn s A lw ={M}=∗
      ∃ (d : mvcc.KBReal) (r g : GName), ⌜A.BkTie = srvBkTie d⌝ ∗
        (SnapshotRow.live g hSnap).be s A lw ∗ TimerSlot.live r ∗
        □ TimerSlot.readRule A.γ d r ∗
        □ (∀ N : CoPset, ⌜↑mvccN ⊆ N⌝ -∗ TimerSlot.live r -∗
          (SnapshotRow.live g hSnap).be s A lw ={N}=∗
          srvBeOwnLentFull s A lw ∗ inv shareN (srvShare A.γ d A.γl) ∗ srvShareQ A.γ d) := by
  iintro H
  imod activateKey hSnap s A lw M $$ H with ⟨%d, %r, %g, %hd, Hbo, Hr, #Hread, #Hret⟩
  imodintro; iexists d, r, g
  isplitr; · ipureintro; exact hd
  iframe Hbo Hr Hread
  iintro !> %N %hn Hr Hbo
  icases Hbo with ⟨Hbo, %b, %hb, #Hi, Hobs⟩
  have hbd : b = d := srvBkTie_inj b d (hb.symm.trans hd)
  subst b
  imod Hret $$ %N %hn Hr Hobs with Hq
  imodintro; iframe Hbo Hi Hq

open srvApi

private theorem imageState_reachable (σ : MvccState) (h : MvccReachable σ) :
    MvccReachable (stAt σ.log σ.crev) := by
  induction h with
  | start => exact MvccReachable.start
  | notify _ _ _ _ _ _ ih => exact ih
  | commit σ h _ => exact MvccReachable.commit σ h
  | compact σ r _ _ hl hc hr ih => exact MvccReachable.compact _ _ ih rfl hl hc hr

/-- Read the current writer under the commit mask, including when a
snapshot owns the frozen writer. The optional evidence for compaction
is returned along with the permission. The image describes the log
independently of any notification in progress. -/
theorem SnapshotRow.timerImage (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF))
    (E : CoPset) (hk : ↑kvsN ⊆ E) (hm : ↑mvccN ⊆ E ∖ ↑kvsN)
    (kv : GoInterface) (γ : MvccName) (γr : ReadNames) (on : Bool) (γs : KVSNames)
    (d : mvcc.KBReal) (r : GName) (P : IProp GF) (S : backend.Data) (X : backend.VData)
    (ql : Qp) (L : mvcc.Log) (pd : Option (List mvcc.Change))
    (C : IProp GF) (F : Int → Prop)
    (agree : ∀ z, ghostVar γs.cr (1 : Qp).half z ∗ C ⊢ ghostVar γs.cr (1 : Qp).half z ∗ C ∗ ⌜F z⌝) :
    let O := backend.obsInX d.γB d.P (mvccW d.gx) P S X
    kvStoreInv kv γ γr on γs ∗ □ TimerSlot.readRule γ d r ∗ TimerSlot.live r ∗
      ghostVar γs.st ql (L, pd) ∗ C ∗ O ={E}=∗
    TimerSlot.live r ∗ ghostVar γs.st ql (L, pd) ∗ C ∗ O ∗
      ∃ c : Int, ⌜F c ∧ imageStOk L c⌝ ∗ ∃ u : Bool, □ mvccImage S L c u := by
  intro O
  haveI := fun σ => Hp.2.2.2.2.2.1 γ σ
  haveI := Hp.1 kv γ
  iintro ⟨Hkv, #Hread, Hr, Hl, Hc, Ho⟩
  iunfold kvStoreInv at Hkv
  icases Hkv with ⟨#Hmv, #Hi⟩
  imod inv_acc hk $$ Hi with ⟨⟨%σ, >Hs, >Hst, >Hcr, >Hsl, >Hnl, >#Hnx, >#Hnn, >#Hrc, >#Hco⟩, Hclose⟩
  icombine Hst Hl gives %hlog
  icases agree σ.crev $$ [$Hcr $Hc] with ⟨Hcr,Hc,%hcrev⟩
  ihave ⟨Hs, %hf⟩ := mvccState_facts Hr kv γ σ $$ [$Hmv $Hs]
  iunfold TimerSlot.readRule at Hread
  imod Hread $$ %σ %P %S %X %(E ∖ ↑kvsN) %hm [$Hr $Hs $Ho] with ⟨Himg, Hr, Hs, Ho⟩
  imod Hclose $$ [Hs Hst Hcr Hsl Hnl] with -
  · inext; iexists σ; iframe Hs Hst Hcr Hsl Hnl Hnx Hnn Hrc Hco
  imodintro; iframe Hr Hl Hc Ho
  iexists σ.crev
  rw [← (Prod.mk.inj hlog.2).1]
  isplitr
  · ipureintro; exact ⟨hcrev, imageState_reachable σ hf.1, hf.2.1⟩
  iexact Himg

def SnapshotRow.timerN : Namespace := nroot .@ "server_backend_timer"

/-- The timer can read until withdrawal. Afterwards a late timer gets the
retirement fact for this file. The caller keeps the unique ticket for withdrawal. -/
def SnapshotRow.timer (γ : MvccName) (d : mvcc.KBReal) (ρ : GName) : IProp GF :=
  iprop(∃ r t : GName, □ TimerSlot.readRule γ d r ∗
    inv SnapshotRow.timerN iprop(TimerSlot.live r ∨ srvRetired ρ ∗ token t))

/-- Take only the backend part. The caller can put back a different
representation, leaving the applier, waiters, and auth state intact. -/
private theorem applyBackendPart (C : AuthC) (s : Loc) (A : apply.AEnv GF)
    (γw : GName) (γA : ApplyNames) (lw : GName) (x : apply.ApplyKV)
    (st : auth.AuthState) (B : IProp GF) (Ch : apply.KChan GF) :
    srvApplyKVC C s A γw γA lw x st B Ch ⊢ B ∗ (∀ B' : IProp GF, B' -∗ srvApplyKVC C s A γw γA lw x st B' Ch) := by
  iintro H
  iunfold srvApplyKVC at H
  icases H with ⟨%ua, Hua, #Hap, Hkv, Hbo, Hra, Har, Hw, Hrd⟩
  isplitl [Hbo]; · iexact Hbo
  iintro %B' Hnew
  iunfold srvApplyKVC
  iexists ua
  isplitl [Hua]; · iexact Hua
  isplitr; · iexact Hap
  isplitl [Hkv]; · iexact Hkv
  isplitl [Hnew]; · iexact Hnew
  isplitl [Hra]; · iexact Hra
  isplitl [Har]; · iexact Har
  isplitl [Hw]; · iexact Hw
  iexact Hrd

/-- Arm the observer before the apply row is assembled. The commit observer
can be allocated while the caller still holds the backend quarter separately. -/
theorem SnapshotRow.publishShare (kv : GoInterface) (γ : MvccName) (d : mvcc.KBReal)
    (ρ : GName) (M : CoPset) :
    isMvcc (GF := GF) kv γ ∗ srvShareQ γ d ={M}=∗
      ∃ g : GName, □ SnapshotRow.timer γ d ρ ∗ TimerSlot.observing γ d g ∗
        (∀ N : CoPset, ⌜↑SnapshotRow.timerN ⊆ N⌝ -∗ ⌜↑mvccN ⊆ N⌝ -∗ srvRetired ρ -∗
          TimerSlot.observing γ d g ={N}=∗ srvShareQ γ d) := by
  iintro ⟨Hmv, Hq⟩
  iunfold srvShareQ at Hq
  icases Hq with ⟨%Pk, Hq⟩
  imod TimerSlot.activate kv γ d Pk M $$ [$Hmv $Hq] with ⟨%r, %g, Hobs, Hr, #Hread, #Hret⟩
  imod (token_alloc (GF := GF)) with ⟨%t, Ht⟩
  imod inv_alloc SnapshotRow.timerN M iprop(TimerSlot.live r ∨ srvRetired ρ ∗ token t) $$ [Hr] with #Hi
  · inext; ileft; iexact Hr
  imodintro; iexists g
  isplitr
  · iintro !>; iunfold SnapshotRow.timer; iexists r, t; iframe Hread Hi
  isplitl [Hobs]; · iexact Hobs
  iintro %N %hn %hm #Hretired Hobs
  imod inv_acc hn $$ Hi with ⟨Hr, Hclose⟩
  imod Hr with (Hr | ⟨-, Ht'⟩)
  · imod Hclose $$ [Ht] with -
    · inext; iright; iframe Hretired Ht
    imod Hret $$ %N %hm Hr Hobs with Hq
    imodintro; iunfold srvShareQ; iexists Pk; iexact Hq
  iexfalso; icases token_exclusive t $$ Ht Ht' with ⟨⟩

/-- Publish once for the installed generation. Snapshot replacement
borrows the lend halves before the swap produces retirement evidence.
The key alone suffices to reclaim the quarter at that later point. -/
theorem SnapshotRow.publish (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (C : AuthC) (s : Loc) (A : apply.AEnv GF) (γw : GName) (γA : ApplyNames)
    (lw ρ : GName) (x : apply.ApplyKV) (st : auth.AuthState) (M : CoPset)
    (Ch : apply.KChan GF := srvApi.srvChan γA lw) :
    isMvcc A.kv A.γ ∗ srvApplyKVC C s A γw γA lw x st (Ch := Ch) ={M}=∗
    ∃ (d : mvcc.KBReal) (g : GName), ⌜A.BkTie = srvBkTie d⌝ ∗
      □ SnapshotRow.timer A.γ d ρ ∗ srvApplyKVC C s A γw γA lw x st ((SnapshotRow.live g hSnap).be s A lw) Ch ∗
      (∀ N : CoPset, ⌜↑SnapshotRow.timerN ⊆ N⌝ -∗ ⌜↑mvccN ⊆ N⌝ -∗ srvRetired ρ -∗
        TimerSlot.observing A.γ d g ={N}=∗ srvShareQ A.γ d) := by
  iintro ⟨Hmv, H⟩
  icases applyBackendPart C s A γw γA lw x st (srvBeOwn s A lw) Ch $$ H with ⟨Hbo, Hback⟩
  icases srvBeOwn_share s A $$ Hbo with ⟨Hbo, %d, %hd, #Hi, Hq⟩
  imod SnapshotRow.publishShare A.kv A.γ d ρ M $$ [$Hmv $Hq] with ⟨%g, #Htimer, Hobs, Hret⟩
  imodintro; iexists d, g
  isplitr; · ipureintro; exact hd
  isplitr; · iintro !>; iexact Htimer
  isplitr [Hret]
  · iapply Hback $$ %((SnapshotRow.live g hSnap).be s A lw)
    isplitl [Hbo]; · iexact Hbo
    iexists d; iframe Hi Hobs; ipureintro; exact hd
  iexact Hret

/-- Read through the generation's published permission, returning the
writer observation and the caller's compaction evidence even if the file retired. -/
theorem SnapshotRow.readWith (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF))
    (E : CoPset) (ht : ↑SnapshotRow.timerN ⊆ E) (hk : ↑kvsN ⊆ E ∖ ↑SnapshotRow.timerN)
    (hm : ↑mvccN ⊆ (E ∖ ↑SnapshotRow.timerN) ∖ ↑kvsN)
    (kv : GoInterface) (γ : MvccName) (γr : ReadNames) (on : Bool) (γs : KVSNames)
    (d : mvcc.KBReal) (ρ : GName) (P : IProp GF) (S : backend.Data) (X : backend.VData)
    (ql : Qp) (L : mvcc.Log) (pd : Option (List mvcc.Change))
    (C : IProp GF) (F : Int → Prop)
    (agree : ∀ z, ghostVar γs.cr (1 : Qp).half z ∗ C ⊢ ghostVar γs.cr (1 : Qp).half z ∗ C ∗ ⌜F z⌝) :
    let O := backend.obsInX d.γB d.P (mvccW d.gx) P S X
    kvStoreInv kv γ γr on γs ∗ □ SnapshotRow.timer γ d ρ ∗
      ghostVar γs.st ql (L, pd) ∗ C ∗ O ={E}=∗
    ghostVar γs.st ql (L, pd) ∗ C ∗ O ∗
      (srvRetired ρ ∨ ∃ c : Int, ⌜F c ∧ imageStOk L c⌝ ∗ ∃ u : Bool, □ mvccImage S L c u) := by
  intro O
  iintro ⟨Hkv, #Htimer, Hl, Hc, Ho⟩
  iunfold SnapshotRow.timer at Htimer
  icases Htimer with ⟨%r, %t, #Hread, #Hi⟩
  imod inv_acc ht $$ Hi with ⟨Hr, Hclose⟩
  imod Hr with (Hr | ⟨#Hret, Ht⟩)
  · imod SnapshotRow.timerImage Hp Hr _ hk hm kv γ γr on γs d r P S X ql L pd C F agree
      $$ [$Hkv $Hread $Hr $Hl $Hc $Ho] with ⟨Hr, Hl, Hc, Ho, Himg⟩
    imod Hclose $$ [Hr] with -
    · inext; ileft; iexact Hr
    imodintro; iframe Hl Hc Ho; iright; iexact Himg
  imod Hclose $$ [Ht] with -
  · inext; iright; iframe Hret Ht
  imodintro; iframe Hl Hc Ho; ileft; iexact Hret

/-- Read through the generation's published permission, returning the
writer observation and both mirror fractions even if the file retired. -/
theorem SnapshotRow.read (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF))
    (E : CoPset) (ht : ↑SnapshotRow.timerN ⊆ E) (hk : ↑kvsN ⊆ E ∖ ↑SnapshotRow.timerN)
    (hm : ↑mvccN ⊆ (E ∖ ↑SnapshotRow.timerN) ∖ ↑kvsN)
    (kv : GoInterface) (γ : MvccName) (γr : ReadNames) (on : Bool) (γs : KVSNames)
    (d : mvcc.KBReal) (ρ : GName) (P : IProp GF) (S : backend.Data) (X : backend.VData)
    (ql qc : Qp) (L : mvcc.Log) (pd : Option (List mvcc.Change)) (c : Int) :
    let O := backend.obsInX d.γB d.P (mvccW d.gx) P S X
    kvStoreInv kv γ γr on γs ∗ □ SnapshotRow.timer γ d ρ ∗
      ghostVar γs.st ql (L, pd) ∗ ghostVar γs.cr qc c ∗ O ={E}=∗
    ghostVar γs.st ql (L, pd) ∗ ghostVar γs.cr qc c ∗ O ∗
      (srvRetired ρ ∨ ⌜imageStOk L c⌝ ∗ ∃ u : Bool, □ mvccImage S L c u) := by
  intro O
  iintro H
  imod SnapshotRow.readWith Hp Hr E ht hk hm kv γ γr on γs d ρ P S X ql L pd
    (ghostVar γs.cr qc c) (fun z => z = c) (by
      intro z
      iintro ⟨Ha,Hb⟩
      icombine Ha Hb gives %he
      iframe Ha Hb; ipureintro; exact he.2) $$ H with ⟨Hl,Hc,Ho,H⟩
  imodintro; iframe Hl Hc Ho
  icases H with (#Hret | ⟨%z,%hz,Himg⟩)
  · ileft; iexact Hret
  obtain ⟨rfl,h⟩ := hz
  iright; iframe Himg; ipureintro; exact h

open etcd_dist.Skel
variable [go_etcd_io.raft.v3.Assumptions]

/-- The pre-commit save uses the same link as the compaction hook and observer.
Saving the index leaves the revision share in the link. -/
theorem SnapshotRow.saveCert [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
    [go_etcd_io.etcd.server.v3.storage.Assumptions]
    (γ : ApplyNames) (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName) :
    srvRaftLogInv (GF := GF) γr.raft ⊢
      lkCertHeld γ (crLink γr lw k0 γil) (srvPr γr k0 γ.ph.ls) (ilCert γr k0 (uint.nat γ.ph.m0.1))
        (batchWrites lw γ.ph.q γ.ph.m0.1) (savedWrites lw γ.ph.q γ.ph.m0.1) :=
  lkCertHeld_writer γ γr lw k0 γil (revisionLink γr lw) rfl

/-- A released batch contains the pending-write token. The active protocol
therefore cannot be midway through a write. This covers the snapshot
freeze too. Both resources are returned to their owners. -/
theorem batchLockInv_ready (γ : ApplyNames) (TM : MetaCI → IProp GF) (s : ApplyState)
    (mi : w64) (w : Bool) :
    batchLockInv γ TM ∗ (consInvAt γ s mi w ∨ consFrozen γ s mi w) ⊢
      batchLockInv γ TM ∗ (consInvAt γ s mi w ∨ consFrozen γ s mi w) ∗
      ⌜s.pending = false ∧ commitOk s (ciEff γ s.k)⌝ := by
  iintro ⟨Hb,H⟩
  icases H with (H | H)
  · iunfold consInvAt at H
    icases H with ⟨Hci,Hs,Hm,Hw,%h1,%h2,%h3,Hf,Hend⟩
    iunfold flightInv at Hf
    cases hpd : s.pending
    case true =>
      icases Hf with ⟨Ht,-⟩
      iunfold batchLockInv at Hb
      icases Hb with ⟨%mm,-,-,Hpend,-⟩
      iexfalso; iapply token_exclusive $$ Ht Hpend
    icases Hf with %hf
    iframe Hb
    isplitl
    · ileft; iunfold consInvAt; iframe Hci Hs Hm Hw Hend
      iunfold flightInv; rw [hpd]; ipureintro; exact ⟨h1,h2,h3,hf⟩
    ipureintro; exact ⟨rfl,hf⟩
  iunfold consFrozen at H
  icases H with ⟨Hci,Hs,Hq,Hm,Hw,%hf,Hend⟩
  iframe Hb
  isplitl
  · iright; iunfold consFrozen; iframe Hci Hs Hq Hm Hw Hend; ipureintro; exact hf
  ipureintro; exact hf.2.2.2

/-- A hook can be followed by a cached index advance for a skipped entry.
Read the window at the index the hook saved, even when the cache is ahead.
The stored index comes from the two halves of the batch metadata mirror. -/
theorem batchLockInv_saved (γ : ApplyNames) (TM : MetaCI → IProp GF) (lw : GName)
    (s : ApplyState) (mi : w64) (w : Bool) :
    let T := fun mm : MetaCI => iprop(TM mm ∗ etcd_dist.Skel.heldAt γ
      (batchWrites lw γ.ph.q γ.ph.m0.1) (savedWrites lw γ.ph.q γ.ph.m0.1) mm.1)
    let R := iprop(batchLockInv γ T ∗ (consInvAt γ s mi w ∨ consFrozen γ s mi w) ∗ lastWriteHalf γ.ph.q s.eff)
    R ⊢ (applyRetired γ ∨ ⌜s.pending = false ∧ commitOk s mi⌝) ∗ R := by
  intro T R
  apply persistent_entails_right
  unfold R
  iintro ⟨Hb,HC,Hs⟩
  icases batchLockInv_ready γ T s mi w $$ [$Hb $HC] with ⟨Hb,HC,%hpd,%hok⟩
  iunfold batchLockInv at Hb
  icases Hb with ⟨%mm,Hm,Htm,-⟩
  isimp only [T] at Htm
  icases Htm with ⟨-,Hheld⟩
  iunfold etcd_dist.Skel.heldAt at Hheld
  icases Hheld with (Hsaved | ⟨-,#Hret⟩)
  rotate_left
  · ileft; iexact Hret
  icases savedWrites_read lw γ.ph.q γ.ph.m0.1 mm.1 s.eff $$ [$Hsaved $Hs] with ⟨-,-,%hl⟩
  iright
  icases HC with (H|H)
  · iunfold consInvAt at H
    icases H with ⟨-,-,Hmt,-,%h1,%h2,-⟩
    icombine Hm Hmt gives %heq
    rw [heq.2] at hl
    ipureintro; exact ⟨hpd, hl, Int.le_trans (consInvAt_mi γ s mi h1 h2) hok.2⟩
  iunfold consFrozen at H
  icases H with ⟨-,-,-,Hmt,-,%hf,-⟩
  icombine Hm Hmt gives %heq
  rw [heq.2] at hl
  ipureintro; exact ⟨hpd, hl, Int.le_trans (Int.le_of_eq (congrArg uint.Z hf.1)) hok.2⟩


/-- Associate the hook's saved evidence with the metadata index of this
batch, retaining the exact same locked data and witness. -/
private theorem savedObs (cl : Cluster) (r : Option Nat) (γ : ApplyNames) (d : mvcc.KBReal)
    (Ir : IProp GF) (Q U : w64 → IProp GF) (S : backend.Data) (X : backend.VData) :
    backend.obsInX d.γB d.P (mvccW d.gx)
      (batchLockInv γ (fun mm => iprop(rtMeta cl r γ.ph d.γB d.P Ir Q mm ∗ U mm.1))) S X ⊣⊢
    backend.obsInX d.γB d.P (mvccW d.gx)
      (batchLockInv γ (rtMeta cl r γ.ph d.γB d.P Ir (fun i => iprop(Q i ∗ U i)))) S X := by
  unfold backend.obsInX batchLockInv rtMeta
  simp only
  constructor
  · iintro ⟨HW,⟨%m,Hm,⟨⟨Hd,Hi,HL,HQ⟩,HF⟩,Hend⟩,Ht⟩
    isplitl [HW]; · iexact HW
    isplitr [Ht]; rotate_left; · iexact Ht
    iexists m; iframe Hm Hend Hd Hi HL HQ HF
  iintro ⟨HW,⟨%m,Hm,⟨Hd,Hi,HL,HQ,HF⟩,Hend⟩,Ht⟩
  isplitl [HW]; · iexact HW
  isplitr [Ht]; rotate_left; · iexact Ht
  iexists m; iframe Hm Hend Hd Hi HL HQ HF

/-- The timer gets the saved rows for the actual batch. Its metadata, MVCC
image, rest buckets and physical claim are tied to one prefix at mi, even
when skipped entries have advanced the cached index. Restore may instead
hold the mirror. In that case return the loan. -/
theorem SnapshotRow.readSaved [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
    [go_etcd_io.etcd.server.v3.storage.Assumptions] (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF))
    (E : CoPset) (ht : ↑SnapshotRow.timerN ⊆ E) (hk : ↑kvsN ⊆ E ∖ ↑SnapshotRow.timerN)
    (hm : ↑mvccN ⊆ (E ∖ ↑SnapshotRow.timerN) ∖ ↑kvsN)
    (kv : GoInterface) (γm : MvccName) (γr : ReadNames) (on : Bool) (nm : SrvLate)
    (hbase : γr.raft = lateRN γr.raft.raft nm) (hkv : nm.γk = γr.kv)
    (d : mvcc.KBReal) (ρ : GName) (γ : ApplyNames) (r : Option Nat)
    (Ir : IProp GF) (Q : w64 → IProp GF) (hP : ciKeys d.P)
    (S : backend.Data) (X : backend.VData) (s : ApplyState) (mi : w64) (w : Bool)
    (lw γil : GName) (k0 : Nat)
    (hz : γr.raft.ai0 = W64 0) (hi0 : uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S) :
    let base := rtMeta γr.raft.raft.cl r γ.ph d.γB d.P Ir Q
    let TM := fun mm : MetaCI => iprop(base mm ∗ etcd_dist.Skel.heldAt γ
      (batchWrites lw γ.ph.q γ.ph.m0.1) (savedWrites lw γ.ph.q γ.ph.m0.1) mm.1)
    let O := backend.obsInX d.γB d.P (mvccW d.gx) (batchLockInv γ TM) S X
    let C := iprop(consInvAt γ s mi w ∨ consFrozen γ s mi w)
    let v := backend.rbData d.P S
    let L := consLk γ (crLink γr lw k0 γil) s
    let R := iprop(C ∗ srvPr γr k0 γ.ph.ls v ∗ O)
    kvStoreInv kv γm γr on nm.γs ∗ □ SnapshotRow.timer γm d ρ ∗ srvRaftLogInv γr.raft ∗
      latePub lw nm ∗ L ∗ R
      ={E}=∗ R ∗ ((L ∗ (applyRetired γ ∨ srvRetired ρ ∨ hkSavedRows γr k0 S)) ∨ (lentAt nm s ∗ (lentAt nm s -∗ L))) := by
  intro base TM O C v L R
  unfold R C O L
  iintro ⟨Hkv,#Htimer,#Hraft,#Hpub,HL,HC,Hpr,Ho⟩
  icases crPeek γ γr lw k0 γil s nm $$ [$Hpub $HL] with (⟨%h,-⟩ | ⟨HL,Hlast,%A,#HA,%ha,Hcr⟩ | Hlent)
  · iunfold backend.obsInX at Ho
    icases Ho with ⟨-,Hb,-⟩
    icases batchLockInv_ready γ TM s mi w $$ [$Hb $HC] with ⟨-,-,%hpd,-⟩
    simp [hpd] at h
  rotate_left
  · imodintro
    isplitl [HC Hpr Ho]; · iframe HC Hpr Ho
    iright; iexact Hlent
  icases writerLink_opened γ γr lw k0 γil s nm $$ [$Hpub $HL] with ⟨HL,Hrest⟩
  ihave #Hreclose : iprop(□ (ghostVar nm.γs.cr (1 : Qp).half.half.half (crevOf γr.kv A) ∗
      lastWriteHalf γ.ph.q s.eff ∗ consLk γ (srvLink γr.raft.raft lw) s ∗
      restLinkAt γr k0 γ.ph.ls s -∗ L)) $$ []
  · iintro !> ⟨Hcr,Hlast,HL,Hrest⟩
    iapply revPut γ γr lw k0 γil s nm A ha
    iframe Hpub HA Hlast
    isplitr [Hcr]; rotate_left
    · ileft; iexact Hcr
    iapply writerLink_close_opened γ γr lw k0 γil s nm
    iframe Hpub HL Hrest
  icases srvLink_open γ γr.raft.raft lw nm s $$ [$Hpub $HL] with ⟨Hix,Hclose⟩
  icases Hix with (⟨Hix,Hf,Hslot⟩ | Hlent)
  rotate_left
  · imodintro
    isplitl [HC Hpr Ho]; · iframe HC Hpr Ho
    iright; iframe Hlent
    iintro Hlent
    iapply Hreclose
    iframe Hcr Hlast Hrest
    iapply Hclose $$ %s
    iright; iexact Hlent
  iunfold backend.obsInX at Ho
  icases Ho with ⟨HW,Hb,Htail⟩
  icases batchLockInv_saved γ base lw s mi w $$ [$Hb $HC $Hlast] with ⟨Hsaved,Hb,HC,Hlast⟩
  ihave Ho : O $$ [HW Hb Htail]
  · unfold O; iunfold backend.obsInX
    isplitl [HW]; · iexact HW
    isplitl [Hb]; · iexact Hb
    iexact Htail
  icases Hsaved with (#Hret | ⟨%hpd,%hok⟩)
  · imodintro
    isplitl [HC Hpr Ho]; · iframe HC Hpr Ho
    ileft; isplitl
    · iapply Hreclose
      iframe Hcr Hlast Hrest
      iapply Hclose $$ %s; ileft; iframe Hix Hf Hslot
    ileft; iexact Hret
  iunfold restLinkAt at Hrest
  icases Hrest with ⟨%e,%he,#Hmeta,Hil⟩
  have ok : commitOk {s with eff := e} mi := ⟨Int.le_trans he hok.1,hok.2⟩
  icases il_commit γr k0 γ.ph.ls {s with eff := e} mi hpd ok v
    $$ [$Hraft $Hpr $Hil] with ⟨Hpr,Hil,%B,#HB,%hf⟩
  iunfold ilLk at Hil
  icases Hil with ⟨%n,Hn,%hbound,#Hrows,#Hreach⟩
  ihave Hil : ilLk (GF := GF) γr k0 γ.ph.ls {s with eff := e} $$ [Hn]
  · iunfold ilLk; iexists n; iframe Hn Hrows Hreach; ipureintro; exact hbound
  iunfold ilReach at Hreach
  icases Hreach with ⟨%D,#HD,%hp⟩
  change uint.Z s.p = uint.Z γr.raft.ai0 + D.length at hp
  ihave %heq := srvRLogLb_eq_of_len γr A D (by omega) $$ [$HA $HD]
  subst D
  ihave #HrowsM := Hmeta
  iunfold batchMetaRows at HrowsM
  ihave %hmeta := HrowsM $$ %B %A HB HD
  have hmBD := hmeta (by rw [← hf.1]; exact hok.1)
    (by have := hok.2; have := hf.1; omega) (Int.le_of_eq hp.symm)
  have hi : uint.Z nm.ai0 + B.length = uint.Z mi := by
    have hh : γr.raft.ai0 = nm.ai0 := congrArg ServerRaftNames.ai0 hbase
    rw [hf.1,hh]
  ihave #HB' : srvRLogLb (GF := GF) (lateRN γr.raft.raft nm) B $$ []
  · rw [← hbase]; iexact HB
  icases ixLinkAt_model γr.raft.raft nm s B (by rw [hi]; exact hok)
    (by rintro j (h | ⟨h,_⟩); exact h.2; simp [hpd] at h)
    $$ [$Hix $HB'] with ⟨%pd,Hst,Hback⟩
  imod SnapshotRow.read Hp Hr E ht hk hm kv γm γr on nm.γs d ρ (batchLockInv γ TM) S X _ (1 : Qp).half.half.half
    (kvModel nm.γk B) pd (crevOf γr.kv A) $$ [Hkv Hst Ho Hcr] with ⟨Hst,Hcr,Ho,Hresult⟩
  · iframe Hkv Htimer Hst Ho Hcr
  ihave Hix := Hback $$ Hst
  ihave Hjoined : iprop(O ∗ C ∗ lpSlotN γr.raft.raft nm γ.ph s ∗
      (srvRetired ρ ∨ hkSavedRows γr k0 S)) $$ [Ho HC Hslot Hresult]
  · icases Hresult with (#Hret | ⟨%hf',%u,#Himg⟩)
    · iframe Ho HC Hslot; ileft; iexact Hret
    ihave Hactive : crActive (GF := GF) γr k0 v S mi s.p $$ []
    · iunfold crActive; iexists B,A,u
      isimp only [hkv, ← hmBD.1] at Himg
      rw [hkv, ← hmBD.1] at hf'
      iframe HB HD Himg; ipureintro; exact ⟨hf.1,hf.2,hp,hmBD.1,hmBD.2,hf'⟩
    let U := heldAt (GF := GF) γ (batchWrites lw γ.ph.q γ.ph.m0.1) (savedWrites lw γ.ph.q γ.ph.m0.1)
    let V := fun m => iprop(Q m ∗ U m)
    have heq := savedObs γr.raft.raft.cl r γ d Ir Q U S X
    have ht := obs_rtMeta γr.raft.raft.cl r γ γ.ph d.γB d.P hP (mvccW d.gx) Ir V S X
    ihave Ho := heq.1 $$ Ho
    icases ht.1 $$ Ho with ⟨Ho,#Hd⟩
    icases obsInX_hkSavedRows_slot γr k0 γ γ.ph d hP Ir V S X v s mi w nm hbase hkv hpd hz hi0
      $$ [$Ho $HC $Hactive $Hslot] with ⟨Ho,HC,Hslot,Hrows⟩
    isplitl [Ho]
    · iapply heq.2; iapply ht.2 $$ [$Ho $Hd]
    iframe HC Hslot; iright; iexact Hrows
  icases Hjoined with ⟨Ho,HC,Hslot,Hresult⟩
  imodintro
  isplitl [HC Hpr Ho]; · iframe HC Hpr Ho
  ileft
  isplitr [Hresult]
  · iapply Hreclose
    iframe Hcr Hlast
    isplitr [Hil]
    · iapply Hclose $$ %s; ileft; iframe Hix Hf Hslot
    iunfold restLinkAt; iexists e; iframe Hil Hmeta; ipureintro; exact he
  iright; iexact Hresult

end timer
end EtcdGrove
end Perennial

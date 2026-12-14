/- W02, G1. Link the first bootstrap at the integrated member. Apply the
cluster and backend proofs to their actual dependencies, so the walk
does not depend on the old bootstrap filesystem or torn-WAL laws. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartLentLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealFreshLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUCertCheck
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUBoot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUClose
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUFinalize
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUBackendFS
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURemoveWp
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUSnap
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFinalize
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornClose
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFDB
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUHardLent
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUHardStop
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.DataBornSnapshotLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.OpenWalLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartSeamsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartMemOkSLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaSnapLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornBackend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornBhLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 320000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
open go_etcd_io.etcd.server.v3.etcdserver.cindex _root_.Perennial.go_etcd_io.etcd.server.v3.storage
open _root_.Perennial.go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org

/-- I-F. Cluster verification needs only the advertised URL check. -/
theorem fresh_callees (L : GooseLocalGS etcdDistGF)
    (hAdv : config.ServerConfig.advertiseMatchesCluster.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (reg : GName) :
    letI : MemStorReg etcdDistGF := ⟨reg⟩
    walkF.callees (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) := by
  letI : MemStorReg etcdDistGF := ⟨reg⟩
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  refine ⟨?_, wp_bootstrapRaft, config.ServerConfig.wp_MemberDir, config.ServerConfig.wp_WALDir,
    config.ServerConfig.wp_PeerDialTimeout, rafthttp.wp_NewRoundTripper, go_humanize.wp_Bytes,
    zap.Logger.wp_Warn, zap.wp_Error, zap.Logger.wp_Info, zap.wp_Uint, zap.wp_String,
    zap.wp_Int', fmt.wp_ErrorfWrap, wp_marshalWALMetadata, membership.RaftCluster.wp_IDFrac⟩
  exact bootstrapCluster.wp_proof
    (bootstrapNewClusterNoWAL.wp_proof
      (config.ServerConfig.VerifyBootstrap.wp_proof config.ServerConfig.wp_hasLocalMember hAdv
        config.wp_CheckDuplicateURL types.URLsMap.wp_String config.ServerConfig.wp_ShouldDiscover fmt.wp_Errorf)
      membership.wp_WithMaxLearners membership.wp_NewClusterFromURLsMap membership.RaftCluster.wp_MemberByName
      config.ServerConfig.wp_BootstrapTimeoutEffective wp_isMemberBootstrapped config.ServerConfig.wp_ShouldDiscover
      types.ID.wp_String fmt.wp_Errorf)
    wp_bootstrapClusterWithWAL

/-- I-B. Specialize the existing backend proof at the hook read law. -/
theorem fresh_backend (L : GooseLocalGS etcdDistGF)
    (hMS : bootstrapBackendMetaSnap.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) :
    EtcdGrove.bootstrapBackend.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro hT hR
  exact bootstrapBackend.wp_proof config.ServerConfig.wp_BackendPath wp_bootstrapBackendExistFree
    wp_NewConsistentIndex storage.wp_NewBackendHooks storage.wp_OpenBackend consistentIndex.wp_SetBackend
    backend.backend.wp_BatchTx schema.wp_CreateMetaBucket consistentIndex.wp_ConsistentIndex
    zap.Logger.wp_Info zap.wp_Uint64 storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave
    backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID
    schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket mvcc.api.mvccApi_mvccW_alloc_law_holds hMS
    wp_bootstrapBackendExistHolds wp_recoverSnapshot backend.backend.wp_Size backend.backend.wp_SizeInUse
    go_humanize.wp_Bytes zap.wp_Int64 zap.wp_String schema.wp_Validate zap.Logger.wp_Error zap.wp_Error
    backend.backend.wp_Close wp_syncBackendDir

/-- I-B, I-F, I-R. Keep the name check when linking the born store’s first start, at the meta-read mode `rd = true`.
W02's `hMS` is proved whole: `bootstrapBackend.metaSnap_rdTrue` (D67 leads 7 and 11; its unlocked reads, W02's
former `hUL`, are the batch lock holder's lent read, `rtBL_metaView`). -/
theorem fresh_backend_exist (L : GooseLocalGS etcdDistGF) :
    EtcdGrove.bootstrapBackend.specFirstExist (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) true := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hMS : bootstrapBackend.metaSnap.lawAt (GF := etcdDistGF) true :=
    bootstrapBackend.metaSnap_rdTrue backend.backend.wp_ReadTx backend.readTx.wp_RLock
      backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
      (backend.readTx.UnsafeRange.wp_proofBL backend.baseReadTx.wp_UnsafeRange) schema.bucket.wp_ID
      schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
  intro hT hR
  exact bootstrapBackend.wp_proofFirstExist true config.ServerConfig.wp_BackendPath
    wp_NewConsistentIndex storage.wp_NewBackendHooks storage.wp_OpenBackend consistentIndex.wp_SetBackend
    backend.backend.wp_BatchTx schema.wp_CreateMetaBucket consistentIndex.wp_ConsistentIndex
    zap.Logger.wp_Info zap.wp_Uint64 storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave
    backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID
    schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket mvcc.api.mvccApi_mvccW_alloc_law_holds hMS
    backend.backend.wp_Size backend.backend.wp_SizeInUse
    go_humanize.wp_Bytes zap.wp_Int64 zap.wp_String schema.wp_Validate zap.Logger.wp_Error zap.wp_Error
    backend.backend.wp_Close wp_syncBackendDir

/-- I-B, I-F. Link `bootstrapBackend.wp_proofVse` + `recoverSnapshot.wp_proofVse` at a `(0, 0)`-snapshot
`ValidSnapshotEntries` spec (Case 1 of W02 `bh`, `bkPreImageU D0`), at the meta-read mode `rd = true` (W02's `hMS`
proved whole by `bootstrapBackend.metaSnap_rdTrue`, D67 lead 11; no `hUL`) and without `Exist` evidence
(`XE := fun _ => True`: the scan's pre does not depend on the `Exist` result here). -/
theorem fresh_backend_vse (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (cfg : config.ServerConfig) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ∀ (WPre WPost : IProp etcdDistGF),
      ({{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
            zapLoggerOk cfg.Logger' ∗ WPre }}
          (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #cfg.Logger'))
            (Val #cfg.DedicatedWALDir'))
        {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
            WPost ∗ (⌜err ≠ GoInterface.nil⌝ ∨
              ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
                ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }}) →
      bootstrapBackend.specVse cfg WPre WPost iprop(False) (fun pr => iprop(⌜pr = (W64 0, W64 0)⌝))
        (fun _ => iprop(True)) (fun _ => iprop(True)) true := by
  obtain ⟨L1, rfl⟩ : ∃ L1, L = atCtx L1 := ⟨L, by cases L; subst hL; rfl⟩
  letI : GooseLocalGS etcdDistGF := atCtx L1
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L1⟩
  intro WPre WPost hVSE hT hR
  have hMS : bootstrapBackend.metaSnap.lawAt (GF := etcdDistGF) true :=
    bootstrapBackend.metaSnap_rdTrue backend.backend.wp_ReadTx backend.readTx.wp_RLock
      backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
      (backend.readTx.UnsafeRange.wp_proofBL backend.baseReadTx.wp_UnsafeRange) schema.bucket.wp_ID
      schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
  have hVseA : wal.ValidSnapshotEntries.specVse (GF := etcdDistGF) cfg (fun _ => iprop(WPre ∗ True)) WPost
      iprop(False) (fun pr => iprop(⌜pr = (W64 0, W64 0)⌝)) (fun _ => iprop(True)) := by
    intro beExist γA γB P bl be _
    iintro %Φ ⟨#Hwpkg, #Hzlg, ⟨HWpre, -⟩, -⟩ HΦ
    wp_apply hVSE $$ [$Hwpkg $Hzlg $HWpre] as %sl %err ⟨HWpost, Hr⟩
    iapply HΦ
    iframe HWpost
    icases Hr with (%he | ⟨%ps, %snaps, #Hsl, #Hsn, %hne, %hnew⟩)
    · ileft; ipureintro; exact he
    · iright
      iexists ps, snaps
      iframe Hsl Hsn
      iright
      iexists (W64 0, W64 0)
      isplitr; · ipureintro; exact ⟨hne, hnew⟩
      isplitr; · ipureintro; rfl
      ileft; itrivial
  have hNBIn : backend.newBackend.specIn (GF := etcdDistGF) :=
    backend.newBackend.wp_proofIn backend.wp_newBoltLoggerZap backend.BackendConfig.wp_mmapSize
      zap.wp_NewNop zap.wp_String zap.wp_Error zap.Logger.wp_Panic backend.wp_newBatchTxBuffered
      backend.backend.wp_run bbolt.wp_Open
  have hOBIn : storage.OpenBackend.specIn (GF := etcdDistGF) :=
    storage.OpenBackend.wp_proofIn config.ServerConfig.wp_BackendPath _root_.Perennial.time.wp_Now
      _root_.Perennial.time.wp_Since _root_.Perennial.time.wp_After zap.wp_String zap.wp_Duration
      zap.Logger.wp_Info (storage.newBackend.wp_proofIn backend.wp_DefaultBackendConfig
        config.ServerConfig.wp_BackendPath zap.Logger.wp_Info zap.wp_Int' zap.wp_Duration
        (backend.New.wp_proofIn hNBIn))
  have hOSBIn : storage.OpenSnapshotBackend.specIn (GF := etcdDistGF) :=
    storage.OpenSnapshotBackend.wp_proofIn raftpb.SnapshotMetadata.wp_GetIndexCC
      snap.Snapshotter.wp_DBFilePath fmt.wp_Errorf os.wp_Rename config.ServerConfig.wp_BackendPath
      filepath.wp_Dir storage.wp_syncDir hOBIn
  have hRSB : storage.RecoverSnapshotBackend.specPrIn (GF := etcdDistGF) :=
    storage.RecoverSnapshotBackend.wp_proofPrIn schema.wp_ReadConsistentIndex raftpb.SnapshotMetadata.wp_GetIndexCC
      zap.wp_Uint64 zap.Logger.wp_Info backend.backend.wp_Close config.ServerConfig.wp_SnapDir snap.wp_New
      hOSBIn
  have hRS : recoverSnapshot.specVse (GF := etcdDistGF) cfg (fun _ => iprop(WPre ∗ True)) WPost iprop(False)
      (fun pr => iprop(⌜pr = (W64 0, W64 0)⌝)) (fun _ => iprop(True)) :=
    recoverSnapshot.wp_proofVse cfg (fun _ => iprop(WPre ∗ True)) WPost iprop(False) (fun pr => iprop(⌜pr = (W64 0, W64 0)⌝))
      (fun _ => iprop(True)) config.ServerConfig.wp_WALDir hVseA wp_newestSnapshotEntry
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.wp_proof
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.wp_proof
      proto.CloneWalCs.wp_proof_linked raftpb.SnapshotMetadata.wp_GetIndexCC
      proto.SizeSnapshot.wp_proof_linked raftpb.ConfState.wp_String zap.wp_Uint64 zap.wp_Int'
      zap.wp_String zap.Logger.wp_Info hRSB consistentIndex.wp_SetBackend consistentIndex.wp_ConsistentIndex
  exact bootstrapBackend.wp_proofVse cfg WPre WPost iprop(False) (fun pr => iprop(⌜pr = (W64 0, W64 0)⌝))
    (fun _ => iprop(True)) (fun _ => iprop(True)) true config.ServerConfig.wp_BackendPath wp_NewConsistentIndex storage.wp_NewBackendHooks
    hOBIn consistentIndex.wp_SetBackend backend.backend.wp_BatchTx schema.wp_CreateMetaBucket
    consistentIndex.wp_ConsistentIndex zap.Logger.wp_Info zap.wp_Uint64 storage.BackendHooks.wp_OnPreCommitUnsafe
    consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange
    schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
    mvcc.api.mvccApi_mvccW_alloc_law_holds hMS hRS backend.backend.wp_Size backend.backend.wp_SizeInUse
    go_humanize.wp_Bytes zap.wp_Int64 zap.wp_String schema.wp_Validate zap.Logger.wp_Error zap.wp_Error
    backend.backend.wp_Close wp_syncBackendDir

/-- I-B, I-F. Link `bootstrapBackend.wp_proofHard` (Case 2 of W02 `bh`, `¬ bkPreImageU D0`, zero `hUL`). -/
theorem fresh_backend_hard (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (cfg : config.ServerConfig) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ∀ (WPre WPost : IProp etcdDistGF),
      ({{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
            zapLoggerOk cfg.Logger' ∗ WPre }}
          (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #cfg.Logger'))
            (Val #cfg.DedicatedWALDir'))
        {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
            WPost ∗ (⌜err ≠ GoInterface.nil⌝ ∨
              ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
                ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }}) →
      bootstrapBackend.specHard cfg WPre WPost := by
  obtain ⟨L1, rfl⟩ : ∃ L1, L = atCtx L1 := ⟨L, by cases L; subst hL; rfl⟩
  letI : GooseLocalGS etcdDistGF := atCtx L1
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L1⟩
  intro WPre WPost hVSE hT hR
  exact bootstrapBackend.wp_proofHard cfg WPre WPost config.ServerConfig.wp_BackendPath wp_NewConsistentIndex
    storage.wp_NewBackendHooks storage.wp_OpenBackend consistentIndex.wp_SetBackend backend.backend.wp_BatchTx
    schema.wp_CreateMetaBucket consistentIndex.wp_ConsistentIndex zap.Logger.wp_Info zap.wp_Uint64
    storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut
    backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID schema.bucket.wp_Name
    schema.bucket.wp_IsSafeRangeBucket backend.backend.wp_ReadTx backend.readTx.wp_RLock backend.readTx.wp_RUnlock
    backend.readTx.wp_UnsafeRange config.ServerConfig.wp_WALDir hVSE wp_newestSnapshotEntry
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.wp_proof
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.wp_proof
    proto.CloneWalCs.wp_proof_linked raftpb.SnapshotMetadata.wp_GetIndexCC
    proto.SizeSnapshot.wp_proof_linked raftpb.ConfState.wp_String zap.wp_Int'
    storage.wp_RecoverSnapshotBackend backend.backend.wp_Size backend.backend.wp_SizeInUse
    go_humanize.wp_Bytes zap.wp_Int64 zap.wp_String schema.wp_Validate zap.Logger.wp_Error zap.wp_Error
    backend.backend.wp_Close

/-- I-F. Check the database name on code's fractional claim. -/
theorem fresh_exist_half (L : GooseLocalGS etcdDistGF) :
    EtcdGrove.bootstrapBackend.existHalfIff.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  exact bootstrapBackendExistHalf.wp_proofIff
    _root_.Perennial.EtcdGrove.walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_Exist

/-- I-W. The member can open inside the WAL store's mask. -/
theorem member_wal_mask : (↑memberUN : CoPset) ⊆ (WalFs.walAuMask \ ↑WalU.walStoreUN) := by
  have h1 : (↑memberUN : CoPset) ## ↑WalFs.walN := ndot_ne_disjoint nroot (by decide)
  have h2 : (↑memberUN : CoPset) ## ↑WalU.walStoreUN := ndot_ne_disjoint nroot (by decide)
  intro q hq
  have hs := Iris.Std.LawfulSet.mem_diff.1 (Iris.Std.LawfulSet.mem_diff.1 (memberUN_sub_dataMU q hq)).1
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨hs.1, fun hn => h1 q ⟨hq, hn⟩⟩, fun hn => h2 q ⟨hq, hn⟩⟩

/-- I-W, I-B. The no-WAL check is available during the nested update of the born data store (`FDB`'s mask
`dataMB`). -/
theorem wal_dataB_mask : (↑WalU.walStoreUN : CoPset) ⊆ (dataMB \ ↑memberUN) := by
  have h1 : (↑WalU.walStoreUN : CoPset) ## ↑dataBN := by unfold dataBN; exact ndot_ne_disjoint nroot (by decide)
  have h2 : (↑WalU.walStoreUN : CoPset) ## ↑(ndot nroot "etcdBackendDb") := ndot_ne_disjoint nroot (by decide)
  have h3 : (↑WalU.walStoreUN : CoPset) ## ↑memberUN := ndot_ne_disjoint nroot (by decide)
  intro q hq
  have hs := Iris.Std.LawfulSet.mem_diff.1 (WalU.walStoreUN_sub_walAuMask q hq)
  unfold dataMB
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨hs.1, fun hn => h1 q ⟨hq, hn⟩⟩, fun hn => h2 q ⟨hq, hn⟩⟩, fun hn => h3 q ⟨hq, hn⟩⟩

/-- I-F, I-B, I-S. The born data store's (`FDB`) first-start operations not yet proved, at their
`skel/Specs/BootOps.lean` statements (`touchMember`, `bootstrapSnapshot`, `removeBackendDurably`, `bootstrapBackend`;
`touchData` is `dataU.touchData_holdsB`, kveq-data `ced73cf20b0`), with the snapshotter's law and the server's rows that read `FDB.snapU` (`snapIs`, G2's
`dataU.serverRows.law`). The Data/K1 lead's (`DataBornTouch`, #92 7665605589's five born-store operations); the
fresh walk takes them until they land, never theorem A. -/
structure BornOps (R : ImgR etcdDistGF) (L : GooseLocalGS etcdDistGF) : Prop where
  tm : ∀ cfg, R.cfgOk cfg → dataU.touchMember.spec (hG := ⟨G, atCtx L⟩) (R.FD L) cfg
  sn : ∀ cfg, R.cfgOk cfg → dataU.bootstrapSnapshot.spec (hG := ⟨G, atCtx L⟩) (R.FD L) cfg
  rm : ∀ cfg, R.cfgOk cfg → dataU.removeBackendDurably.spec (hG := ⟨G, atCtx L⟩) (R.FD L) cfg
  bb : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
    ∀ cfg, R.cfgOk cfg → dataU.bootstrapBackend.spec (hG := ⟨G, atCtx L⟩) (R.FD L) cfg
  snapIs : ∀ cfg, R.cfgOk cfg → dataU.snapIs.law (hG := ⟨G, atCtx L⟩) (R.FD L) cfg
  rows : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; dataU.serverRows.law R L true
  /-- (G1, ledger W45 Addendum 9) `bootstrapBackend(cfg, true)` at a torn first `Save`: the WAL store kept
  (`WalU.walHardU`), the data store's handle; an error or the record (`WalU.walHardBU`). The data side's (Data/K1;
  robust's twin `btfTornOpen.law`). -/
  bh : ∀ cfg, R.cfgOk cfg → walU.backendHard.spec (hG := ⟨G, atCtx L⟩) (R.FW L) (R.FD L) cfg
  /-- (G1) `bootstrapWALFromSnapshot` at a torn first `Save` does not return. T1's: the torn arm over the store's lent
  rows (`wp_tornLentG`, as `Robust.walHaveTornW`), the hard-stop arm (`walDecStopI`) awaiting a lent lemma. -/
  oh : ∀ cfg, R.cfgOk cfg → walU.openHard.spec (hG := ⟨G, atCtx L⟩) (R.FW L) cfg

/-- I-F, I-B, I-S. The remaining open born-store operation at `FDB` (G2's `dataU.serverRows.law`). Every other `DataUI`
operation and WAL-side hard call is proved at `FDB`: `bootstrapSnapshot` (`X04.fresh_snapshot_fdb`), `touchMember`
(`dataU.touchMember_holdsB`), `touchData` (`dataU.touchData_holdsB`), `removeBackendDurably`
(`dataU.removeBackendDurably_holdsB` over `snapUB` and `etcdFsNoErr.on`), `snapIs` (`dataU.snapIs_holdsB`), `oh`
(`WalU.walU_openHard` + `WalU.walU_openHardStop`), `bh` (`walU_backendHard_FDB` over `fresh_backend_vse`,
`fresh_backend_hard`, and `WalU.walHardU_vse_torn.law`), `Finalize` (`dataBorn.finalize_wp`), `Close`
(`dataBorn.backendClose_wp`), and `dataHandover` (`X04.dataHandoverPin`). -/
structure BornOpsOpen (R : ImgR etcdDistGF) (L : GooseLocalGS etcdDistGF) : Prop where
  rows : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; dataU.serverRows.law R L true

variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (a : Inputs)

/-- I-F, I-B, I-S. **Instantiate `X04.BornOps` at the actual `FDB`**, discharging `rm`
(`dataU.removeBackendDurably_holdsB` over `FDB.snapU := snapUB` and `etcdFsNoErr.on`), `snapIs`
(`dataU.snapIs_holdsB`), `tm` (`dataU.touchMember_holdsB` over `fileutil.wp_TouchDirAll`), `sn`
(`X04.fresh_snapshot_fdb`), `oh` (`WalU.walU_openHard` + `WalU.walU_openHardStop`), and `bh` (`walU_backendHard_FDB`
over `hVseTorn`, at the meta-read mode `rd = true`), leaving only `BornOpsOpen` (`rows`) and `bb` (`hbb`, `fresh_backend_fdb`'s). -/
theorem bornOps_at_FDB [π : NetProtoGS] (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (hOpen : BornOpsOpen (member c d bl i a) L)
    (hVseTorn : WalU.walHardU_vse_torn.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
      (memberWalLoc (memberNameD d i)))
    (hbb : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      ∀ cfg, (member c d bl i a).cfgOk cfg →
        dataU.bootstrapBackend.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FD L) cfg) :
    BornOps (member c d bl i a) L := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let u := memberDataNU c d bl i
  let im := image c d bl
  let cl := (memberClD c d bl).γ.cl
  let p : BackendPU etcdDistGF := ⟨cl, 2^48 - 1⟩
  have hne : Fs.FsNoErrOn (backendPathsOf u.dd) :=
    let ⟨Sio, hi, hp, h1, h2⟩ := etcdFsNoErr.ok
    ⟨Sio, hi, h1, h2, fun p _ => hp p⟩
  refine {
    tm := fun cfg hc => dataU.touchMember_holdsB u im sameImage p L cfg hc.1.symm
      (walfs.fileutil.wp_TouchDirAll (hG := (⟨G, atCtx L⟩ : HeapGS .hasLC etcdDistGF))) (seamLbStar c d i L)
    sn := fresh_snapshot_fdb c d bl i a L
    rm := fun cfg hc => dataU.removeBackendDurably_holdsB u im sameImage p L cfg hc.1.symm
      hne wp_removeBackendDurably (seamLbStar c d i L)
    bb := hbb
    snapIs := fun cfg hc => dataU.snapIs_holdsB u im sameImage p L cfg hc.1.symm (seamLbStar c d i L)
    rows := hOpen.rows
    bh := fun cfg hc => walU_backendHard_FDB (memberWalLoc (memberNameD d i)) u im sameImage p L hL cfg
      hc.1.symm hc.2 rfl (by change 2^48 - 1 + 7 + bootWB ≤ backend.wbInit; decide)
      srvWalVSE_linked hVseTorn (fresh_exist_half L)
      (fun WPre WPost hVSE => fresh_backend_vse L hL cfg WPre WPost hVSE)
      (fun WPre WPost hVSE => fresh_backend_hard L hL cfg WPre WPost hVSE) (seamLbStar c d i L)
    oh := fun cfg hc hU γw bkl =>
      WalU.walU_openHard config.ServerConfig.wp_WALDir zap.Logger.wp_Fatal zap.Logger.wp_Info zap.wp_Error
        raftpb.SnapshotMetadata.wp_GetIndexCC raftpb.SnapshotMetadata.wp_GetTermCC srvWalOpen_linked
        srvWalReadAll_linked srvWalClose_linked srvWalRepair_linked srvWalRepairHeld_linked srvWalDrop_linked
        wp_unmarshalWALMetadata (memberWalLoc (memberNameD d i)) cfg hc.2 hU
        (WalU.walU_openHardStop config.ServerConfig.wp_WALDir zap.Logger.wp_Fatal zap.Logger.wp_Info zap.wp_Error
          raftpb.SnapshotMetadata.wp_GetIndexCC raftpb.SnapshotMetadata.wp_GetTermCC srvWalOpen_linked
          srvWalReadAll_linked srvWalClose_linked srvWalRepair_linked srvWalRepairHeld_linked
          (memberWalLoc (memberNameD d i)) cfg) γw bkl }

/-- I-F, I-W, I-B. The complete G1 walk at this generation, on the born data store (`FDB`). Its open
dependencies are the advertised URL check, the open certificate (`bootCert.law`), the WAL creation call and the born
store's operations (`BornOps`). -/
theorem fresh_walk [π : NetProtoGS] (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hAdv : config.ServerConfig.advertiseMatchesCluster.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hCert : bootCert.law ((member c d bl i a).FD L))
    (hOps : BornOps (member c d bl i a) L)
    (hCreate : ∀ cfg, (member c d bl i a).cfgOk cfg →
      walU.Create.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FW L) cfg) :
    bootstrap.specFresh (member c d bl i a) L := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let ℓ := memberWalLoc (memberNameD d i)
  let u := memberDataNU c d bl i
  let im := image c d bl
  let cl := (memberClD c d bl).γ.cl
  let p : BackendPU etcdDistGF := ⟨cl, 2^48 - 1⟩
  apply bootstrap.specFresh_holds
  refine {
    callees := fresh_callees L hAdv
    ex := fun cfg hc => WalU.walU_exist_spec ?_ ℓ L hL cfg hc.2
    un := fun cfg hc => WalU.walU_unsaved_spec ?_ ℓ L hL cfg hc.2
    dis := fun cfg hc => WalU.walU_discard_spec ?_ ℓ L hL cfg hc.2
    cr := hCreate
    bh := hOps.bh
    dwh := fun cfg hc => WalU.walU_dirWHard_spec ?_ ℓ L hL cfg hc.2
    oh := hOps.oh
    rm := hOps.rm
    bb := hOps.bb ht
    sn := hOps.sn
    td := fun cfg hc => dataU.touchData_holdsB u im sameImage p L cfg hc.1.symm
      (walfs.fileutil.wp_TouchDirAll (hG := (⟨G, atCtx L⟩ : HeapGS .hasLC etcdDistGF))) (seamLbStar c d i L)
    tm := hOps.tm
    fin := fun cfg _ => dataBorn.finalize_wp u im sameImage p L cfg bootstrappedCluster.wp_FinalizePr (seamLbStar c d i L)
    close := dataBorn.backendClose_wp u im sameImage p L bootstrappedBackend.wp_Close (seamLbStar c d i L)
    snapIs := hOps.snapIs
    em := skelK_IF_removed cl
    di := skelK_IF_discard cl
    op := skelK_IF_open cl
    pi := skelK_IF_preImage cl
    wn := WalU.walU_isNone ℓ L hL _ wal_dataB_mask
    cert := hCert
    cmk := skelK_IF_createMOk cl
    mW := member_wal_mask
    mD := memberUN_sub_dataMB
    wh := fun _ => rfl }
  · intro L0
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩
    intro _ _ _ _
    exact walfs.wal.wp_ExistFree walCodec walSrvMr
  · intro L0
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩
    intro _ _ _ _
    exact walfs.wal.wp_Unsaved walSrvMr walSrvU walSrvU_ok walSrvU_snapCoh wal_decEnvSupply
  · intro L0
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩
    intro _ _ _ _
    exact walfs.wal.wp_Discard walSrvMr
  · intro L0
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩
    intro _ _ _
    exact walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_IsDirWriteable

/-- I-F, I-B, I-W. The actual first-start constructor through the handover inputs, on the born data store
(`FDB`): the open certificate at the opened store's names (`bootCert.law`, T3's), the born store's operations
(`BornOps`, the Data/K1 lead's), the WAL's creation and the two handovers (W45, D59). -/
theorem fresh_linked [π : NetProtoGS]
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (he : EtcdEnv d)
    (hfips : crypto.fips140.GodebugFips140Off) (hs : Robust.MemberDiskI.StartOk c d bl)
    (hAdv : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      config.ServerConfig.advertiseMatchesCluster.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hCert : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      bootCert.law ((member c d bl i a).FD L))
    (hOps : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx → BornOps (member c d bl i a) L)
    (hCreate : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      ∀ cfg, (member c d bl i a).cfgOk cfg →
        walU.Create.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FW L) cfg)
    (hWh : ImgR.walHandover.spec (member c d bl i a) (memberRc (G := G) (memberDataNU c d bl i).γsd)
      (memberRn (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd)) (hDhP : ImgR.dataHandoverPin.spec (member c d bl i a) a.seams)
    (hsd : ∀ L γw γd γf, (a.seams L γw γd γf).Sd =
      (letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
        bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf)) :
    newServerFresh.toHandover (member c d bl i a) a.seams (memberDataNU c d bl i).γsd
      (memberRn (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd) c d bl i :=
  fresh_of_bootstrap c d bl i a Hd Hcls hb he hfips hs
    (fun L hl ht => fresh_walk c d bl i a L hl ht hb (hAdv L hl ht) (hCert L hl ht) (hOps L hl) (hCreate L hl ht))
    (fun L hl => (hOps L hl).rows) hWh hDhP hsd

/-- I-W, I-R. **W27's WAL rows at a first start, at the member** (`freshSeamW.law`; WAL lead 23, codex-1's caller tie,
its `w18At_after_hide` shape): the fresh code handle `codeWFL` gives `sdAtR`, `allocatedR` and the generation's pin at
its own binding (`walPinF γf (γw, u.γc)` with `storeBindR γw u.γc u.x`, `Qs`'s existential), and the node's rows
`memberRn` at the started node (`γrn.walK`, `γrn.wal.h`) give its binding, the area at its WAL and the handed mark.
`hQ` names the seam's `Qo`/`Qs` (at RealCheck's inputs, `X04.seams`'s by definition). -/
theorem freshSeamW
    (hQ : ∀ L γw γd γf, (a.seams L γw γd γf).Qo = seamQo L γw γf ∧
      (a.seams L γw γd γf).Qs = seamQs d i L γw γd γf)
    (hcw : ∀ L γw γf h, a.codeWF L γw γf h =
      codeWFL (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd L γw γf h) :
    freshSeamW.law (member c d bl i a) a.seams (memberRn (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd) := by
  intro L hL
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γw γd γf wh γrn i0
  obtain ⟨hQo, hQs⟩ := hQ L γw γd γf
  rw [hQo, hQs]
  have hc : (member c d bl i a).CodeWF L γw γf wh =
      codeWFL (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd L γw γf wh := by
    show a.codeWF L γw γf wh = _
    exact hcw L γw γf wh
  rw [hc]
  iintro #Hc #HRn
  imodintro
  isplitr
  · iexact Hc
  iunfold codeWFL at Hc
  icases Hc with ⟨-, %u, %g, #Hsd, #Hbu, #Ha, -, #HpK, -, #Hdu⟩
  ihave #Hp := walPinK_F γf γw u.ν.cm u.γc $$ HpK
  iunfold memberRn at HRn
  icases HRn with ⟨#Hfr, #Harea, #Hhd, #Hdn⟩
  icases freshRecU_recs (G := G) L γw (memberDataNU c d bl i).γsd γf γrn.walK $$ Hfr with ⟨-, #Hb, -⟩
  -- (I-W; WAL lead 84, codex-1's caller tie) the two lend records at `γw` name one committed log: the handover's
  -- deposit `u` (the live pin's) is the started node's
  ihave %hcm := WalU.depRecU_agree γw u γrn.walK $$ Hdu Hdn
  isplitr
  · iunfold seamQo; iframe Ha Hb Hhd
    iintro !> %l #Hl %hl
    iunfold Perennial.EtcdGrove.walCommitLb at Hl
    iapply floorNz_handed
    iunfold walPinNz
    iexists γw, u.γc, u.ν.cm, l
    iframe HpK
    isplitr
    · rw [hcm]; iexact Hl
    ipureintro; exact hl
  iunfold seamQs
  isplitr
  · iexists (memberDataNU c d bl i).γsd; iexact Hsd
  iframe Harea
  iexists u.γc, u.x
  iframe Hbu Hp

/-- I-W, I-R, I-S, I-B. **W27's own rows at a first start, at the member** (`freshSeamR.law`; WAL lead 24, ledger
"W02's `freshSeam.law` split by owner"): at `X04.seams` (`hKS`, `rfl` at RealCheck's inputs) they are the restart's:
`seams_tkMono`, `seams_rmOpt`, `seams_cb`; `Mem` from the core's raft names (`freshReturn`'s) and the node's snapshot
location; `Rm` the born store's (`rfl`); `RD` is `True`. -/
theorem freshSeamR (π : NetProtoGS) (hKS : a.seams = seams G π bl c d i) :
    freshSeamR.law (member c d bl i a) a.seams (memberDataNU c d bl i).γsd c.γ := by
  intro L hL
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro srv ρ γw γd γf γrn r hr hsl
  rw [hKS]
  refine ⟨fun s c0 => ⟨seams_tkMono c d bl i π L γw γd γf s c0, seams_rmOpt c d bl i π L γw γd γf s c0⟩,
    ⟨⟨r, hr⟩, ?_⟩, rfl, seams_cb c d bl i π L γw γd γf, seams_hn c d bl i π L γw γd γf, ?_⟩
  · rw [hr] at hsl; exact hsl
  · show ⊢ (iprop(True) : IProp etcdDistGF)
    ipureintro; trivial

/-- I-B, I-F. The backend field of `BornOps` at the real member (moved here from `DataBornBackendLinked.lean`, D67
lead 7): `dataU.bootstrapBackend_holdsB` over `fresh_backend_exist` (W02's `hMS` proved, D67 lead 11), `fresh_exist_half` and `bornOpenGlue_holds`. -/
theorem fresh_backend_fdb [_π : NetProtoGS] (L : GooseLocalGS etcdDistGF)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    :
    ∀ cfg, (member c d bl i a).cfgOk cfg →
      dataU.bootstrapBackend.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FD L) cfg := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hT : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by rw [ht]; unfold etcdThreads; omega⟩
  have hR : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at hb; omega⟩
  intro cfg hc
  exact dataU.bootstrapBackend_holdsB (memberDataNU c d bl i) (image c d bl) sameImage
    ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L cfg hc.1.symm rfl
    (fun _ _ _ h1 h2 => Eq.trans h1 h2) (by change 2^48 - 1 + 7 + bootWB ≤ backend.wbInit; decide) (by trivial) hT hR
    (fresh_backend_exist L) (fresh_exist_half L) (seamLbStar c d i L)

/-- I-F, I-B, I-W, I-S. **W02 assembled at the actual `FDB`**: discharges `td`, `tm`, `sn`, `rm`, `snapIs`, `fin`, `close`, and
`hDhP` (`X04.dataHandoverPin`), leaving only the genuinely open inputs: the 3 OS/URL laws (`hWE`, `hRA`, `hAdv`,
pending landing of `osmodel-int` and `link-holes-adv`), `hCert` (`bootCert.law` at `FDB`, T3-open), `hOpsOpen` (`rows`,
`bh`, `ohs`), `bb`'s inputs proved (W02 `hMS`'s unlocked reads, `hUL` until D67 lead 11; `bornOpenGlue_holds`), `hBF` (`walKeep_crashKBF.law`, codex-1's; W02's `hWh` is realized over it,
`X04.walHandover`, WAL lead 19) with W18' (`hcw`), and the
startup obligations `hStart` (the shared install step and the run proof at the installed writer link). The ticket
comes from the pinned handover at the server’s actual backend. The seam’s WAL rows (`freshSeamW`,
`freshSeamR`) are discharged at `X04.seams` (`hKS`); the loop's WAL view is the handover's release, at the started node's deposit (WAL
lead 26, `freshReturn`). -/
theorem fresh_linked_fdb [π : NetProtoGS]
    (hlb : ∀ L γf j, a.lb L γf j = walLbF (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (P := skelP) walOf γf j)
    (hsd : ∀ L γw γd γf, (a.seams L γw γd γf).Sd =
      (letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
        bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf))
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (he : EtcdEnv d)
    (hfips : crypto.fips140.GodebugFips140Off) (hs : Robust.MemberDiskI.StartOk c d bl)
    (hCreate : ∀
      (_ : ∀ (L0 : GooseLocalGS etcdDistGF) [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
        os.File.Write.specEmptyNE (GF := etcdDistGF) (hG := ⟨G, atCtx L0⟩))
      (_ : ∀ (L0 : GooseLocalGS etcdDistGF) [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
        os.RemoveAll.specSubSNE (GF := etcdDistGF) (hG := ⟨G, atCtx L0⟩))
      (L : GooseLocalGS etcdDistGF), L.goose_go_local_context = lctx →
      ∀ cfg, (member c d bl i a).cfgOk cfg →
        walU.Create.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FW L) cfg)
    (hWE : ∀ (L0 : GooseLocalGS etcdDistGF) [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.File.Write.specEmptyNE (GF := etcdDistGF) (hG := ⟨G, atCtx L0⟩))
    (hRA : ∀ (L0 : GooseLocalGS etcdDistGF) [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.RemoveAll.specSubSNE (GF := etcdDistGF) (hG := ⟨G, atCtx L0⟩))
    (hAdv : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      config.ServerConfig.advertiseMatchesCluster.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hCert : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      bootCert.law ((member c d bl i a).FD L))
    (hOpsOpen : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      BornOpsOpen (member c d bl i a) L)
    (hVseTorn : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      WalU.walHardU_vse_torn.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (memberWalLoc (memberNameD d i)))
    -- (W02's `hWh`, WAL lead 19) realized (`X04.walHandover`) over codex-1's `walKeep_crashKBF.law` and W18' (`hcw`)
    (hBF : walKeep_crashKBF.law (GF := etcdDistGF))
    (hcw : ∀ L γw γf h, a.codeWF L γw γf h =
      codeWFL (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd L γw γf h)
    -- (WAL leads 23, 24) the seam is `X04.seams` (`rfl` at RealCheck's inputs): `freshSeamW` gives its `Qo`/`Qs` at the
    -- started node, `freshSeamR` its own rows
    (hKS : a.seams = seams G π bl c d i)
    (hStart : bornInstall c d bl i ∧
      ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf γil : GName) (s : Loc) (c0 : Nat),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      SrvLent.startOk ((a.seams L γw γd γf).modeAt s c0) →
        EtcdServer.run.spec (GF := etcdDistGF) (some ((a.seams L γw γd γf).modeAt s c0)) srvStopLeft
          (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil))
    -- (WAL lead 63) the main crash core's retired floor at the crashed WAL's evidence (W06's floor registry carry)
    (hcore : crashCoreF.law (GF := etcdDistGF)) :
    newServerFresh.law (ImgR.IB (member c d bl i a)) c d bl i :=
  newServerFresh_law_of_handover _ _ _ c d bl i _
    (fresh_linked c d bl i a Hd Hcls hb he hfips hs hAdv hCert
      (fun L hl => bornOps_at_FDB c d bl i a L hl (hOpsOpen L hl) (hVseTorn L hl)
        (fun ht => fresh_backend_fdb c d bl i a L ht hb))
<<<<<<< HEAD
      (fun L hl _ => hCreate hWE hRA L hl) (walHandover c d bl i a hBF hlb hcw) (dataHandoverPin c d bl i a hlb π hKS hcore) hsd)
=======
      (fun L hl _ => hCreate hWE hRA L hl) (walHandover c d bl i a hBF hlb hcw) (dataHandoverPin c d bl i a (X04.bornStoreFloor_holds (memberDataNU c d bl i)) hlb π hKS hcore) hsd)
>>>>>>> a928023f28e
    (freshSeamW c d bl i a (fun L γw γd γf => by rw [hKS]; exact ⟨rfl, rfl⟩) hcw)
    (freshSeamR c d bl i a π hKS)
    (by rw [hKS]; intro L _; exact seams_memOkS c d bl i π hStart.1 L) (fun L γw γd γf γil s c0 hok =>
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      EtcdServer.wp_StartL_of_run (hG := ⟨G, atCtx L⟩)
        (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil)
        ((a.seams L γw γd γf).modeAt s c0) (hStart.2 L γw γd γf γil s c0 hok))

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel

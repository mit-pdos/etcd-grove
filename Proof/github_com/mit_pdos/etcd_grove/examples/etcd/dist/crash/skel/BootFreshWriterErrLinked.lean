/- Lean-first. **The guarded writer's first start with readable errors** (p2-su-err, 2026-12-24): `fresh_walkWriter` and
`fresh_callWriter` at `errReadable` (`Spec/errors/ErrReadable.lean`), each part of the walk from its linked result there
(`etcdserver/BootErrLinked.lean`). `transport.NewTimeoutTransport.specReadable` is the one hypothesis. Linking tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootErrLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.BootFreshWriterCallLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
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

/-- `fresh_callees` with readable errors, from the row not settled. -/
theorem fresh_calleesRd (L : GooseLocalGS etcdDistGF)
    (hNTT : transport.NewTimeoutTransport.specReadable (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (reg : GName) :
    letI : MemStorReg etcdDistGF := ⟨reg⟩
    walkF.calleesErr transport.tlsNone (errReadable (hG := ⟨G, atCtx L⟩)) (errReadable (hG := ⟨G, atCtx L⟩)) (GF := etcdDistGF)
      (hG := ⟨G, atCtx L⟩) := by
  letI : MemStorReg etcdDistGF := ⟨reg⟩
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  exact ⟨wp_bootstrapClusterFreshRd, wp_bootstrapRaft, config.ServerConfig.wp_MemberDir, config.ServerConfig.wp_WALDir,
    config.ServerConfig.wp_PeerDialTimeout, rafthttp.wp_NewRoundTripperRd hNTT, go_humanize.wp_Bytes,
    zap.Logger.wp_Warn, zap.wp_Error, zap.Logger.wp_Info, zap.wp_Uint, zap.wp_String,
    zap.wp_Int', fmt.wp_ErrorfWrapRd, wp_marshalWALMetadata, membership.RaftCluster.wp_IDFrac⟩

/-- `fresh_backend_hard` with readable errors. -/
theorem fresh_backend_hardRd (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (cfg : config.ServerConfig) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ∀ (WPre WPost : IProp etcdDistGF),
      EtcdGrove.vseZeroErr errReadable cfg.Logger' cfg.DedicatedWALDir' WPre WPost →
      bootstrapBackend.specHardErr errReadable cfg WPre WPost := by
  obtain ⟨L1, rfl⟩ : ∃ L1, L = atCtx L1 := ⟨L, by cases L; subst hL; rfl⟩
  letI : GooseLocalGS etcdDistGF := atCtx L1
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L1⟩
  intro WPre WPost hVSE hT hR
  exact bootstrapBackend.wp_proofHardErr errReadable cfg WPre WPost config.ServerConfig.wp_BackendPath wp_NewConsistentIndex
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
    go_humanize.wp_Bytes zap.wp_Int64 zap.wp_String schema.wp_ValidateRd zap.Logger.wp_Error zap.wp_Error
    backend.backend.wp_Close

/-- `fresh_backend_hardPre` with readable errors. -/
theorem fresh_backend_hardPreRd (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (cfg : config.ServerConfig) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ∀ (WPre WPost : IProp etcdDistGF),
      EtcdGrove.vseZeroErr errReadable cfg.Logger' cfg.DedicatedWALDir' WPre WPost →
      bootstrapBackend.specHardPreErr errReadable cfg WPre WPost := by
  obtain ⟨L1, rfl⟩ : ∃ L1, L = atCtx L1 := ⟨L, by cases L; subst hL; rfl⟩
  letI : GooseLocalGS etcdDistGF := atCtx L1
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L1⟩
  intro WPre WPost hVSE hT hR
  exact bootstrapBackend.wp_proofHardPreErr errReadable cfg WPre WPost config.ServerConfig.wp_BackendPath wp_NewConsistentIndex
    storage.wp_NewBackendHooksG storage.wp_OpenBackendInG consistentIndex.wp_SetBackend backend.backend.wp_BatchTxG
    schema.wp_CreateMetaBucketG consistentIndex.wp_ConsistentIndex zap.Logger.wp_Info zap.wp_Uint64
    storage.BackendHooks.wp_OnPreCommitUnsafeG consistentIndex.wp_UnsafeSave
    schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
    backend.backend.wp_ReadTxG backend.readTx.wp_RLockG backend.readTx.wp_RUnlockG backend.readTx.wp_UnsafeRangeG
    config.ServerConfig.wp_WALDir hVSE wp_newestSnapshotEntry
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetTerm.wp_proof
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.wp_proof
    proto.CloneWalCs.wp_proof_linked raftpb.SnapshotMetadata.wp_GetIndexCC
    proto.SizeSnapshot.wp_proof_linked raftpb.ConfState.wp_String zap.wp_Int'
    storage.wp_RecoverSnapshotBackend backend.backend.wp_Size backend.backend.wp_SizeInUseG
    go_humanize.wp_Bytes zap.wp_Int64 zap.wp_String schema.wp_ValidateRd zap.Logger.wp_Error zap.wp_Error
    backend.backend.wp_CloseG wp_syncBackendDir

variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (a : Inputs)

/-- `fresh_bhPre` with readable errors. -/
theorem fresh_bhPreRd [π : NetProtoGS] (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx) (OC : GName → IProp etcdDistGF) :
    ∀ cfg, (member c d bl i a).cfgOk cfg →
      walU.backendHard.specErr (errReadable (hG := ⟨G, atCtx L⟩)) (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FW L)
        { (member c d bl i a).FD L with openCertU := OC } cfg := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  exact fun cfg hc => walU_backendHard_FDBPErr errReadable (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i) (image c d bl)
    sameImage (⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ : BackendPU etcdDistGF) L hL cfg
    hc.1.symm hc.2 rfl (by change 2^48 - 1 + 7 + bootWB ≤ backend.wbInit; decide)
    srvWalVSE_linkedRd (WalU.walHardU_vse_torn_lawErr_holds errReadable srvWalVSE_linkedRd _) (fresh_exist_half L)
    (fun WPre WPost hVSE => fresh_backend_hardPreRd L hL cfg WPre WPost hVSE)
    (fun WPre WPost hVSE => fresh_backend_hardRd L hL cfg WPre WPost hVSE) (seamLbStar c d i L) OC

/-- `fresh_bhWriter` with readable errors. -/
theorem fresh_bhWriterRd [π : NetProtoGS] (lw γl gr : GName) (γs : srvApi.KVSNames)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hc : (member c d bl i a).cfgOk cfg) :
    walU.backendHard.specErr (errReadable (hG := ⟨G, atCtx L⟩)) (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FW L)
      ((memberFreshWriter c d bl i a lw γl gr γs).FD L) cfg := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro _ _ γw γd ss Q Lk γr k0 Ir
  have h := fresh_bhPreRd c d bl i a L hL (fun _ => iprop(True)) cfg hc
  simp only [member, ImgR.ofParts, parts, memberFreshWriter, freshWalkData, FDB] at h ⊢
  iintro %Φ ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, ⟨%hpin, #Hlog, #Hlb⟩, H14, H15⟩ HΦ
  obtain ⟨rfl, hraft, hkv⟩ := hpin
  isimp only [freshWalkLink] at H14
  icases H14 with ⟨H14, -⟩
  iapply (h γw γd ss Q (crLink γr lw k0 γl) γr k0 Ir) $$ [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15]
  · iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15
    iunfold openLinkB
    iframe Hlog Hlb
    isplitr
    · ipureintro; rw [hraft]; exact ⟨rfl, rfl, rfl, hkv.1⟩
    ihave Hcert := bootLinkCert_writer (writeLink (revisionLink γr lw)) γr k0 γl $$ Hlog
    iExactEq Hcert; rfl
  iexact HΦ

/-- What the walk takes of the member's stores and callees, with readable errors. -/
theorem fresh_walkHypsRd [π : NetProtoGS] (lw γl gr : GName) (γs : srvApi.KVSNames) (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hNTT : transport.NewTimeoutTransport.specReadable (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) :
    walkF.hypsErr transport.tlsNone (errReadable (hG := ⟨G, atCtx L⟩)) (errReadable (hG := ⟨G, atCtx L⟩))
      (memberFreshWriter c d bl i a lw γl gr γs) L := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let ℓ := memberWalLoc (memberNameD d i)
  let u := memberDataNU c d bl i
  let im := image c d bl
  let cl := (memberClD c d bl).γ.cl
  let p : BackendPU etcdDistGF := ⟨cl, 2^48 - 1⟩
  have hne : Fs.FsNoErrOn (backendPathsOf u.dd) :=
    let ⟨Sio, hi, hp, h1, h2⟩ := etcdFsNoErr.ok
    ⟨Sio, hi, h1, h2, fun p _ => hp p⟩
  have hT : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by rw [ht]; unfold etcdThreads; omega⟩
  have hR : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at hb; omega⟩
  refine {
    callees := fresh_calleesRd L hNTT
    ex := fun cfg hc => WalU.walU_exist_spec ?_ ℓ L hL cfg hc.2
    un := fun cfg hc => WalU.walU_unsaved_spec ?_ ℓ L hL cfg hc.2
    dis := fun cfg hc => WalU.walU_discard_specErr errReadable ℓ L hL ?_ cfg hc.2
    cr := X04.create c d bl i a L hL
    bh := fun cfg hc => fresh_bhWriterRd c d bl i a lw γl gr γs L hL cfg hc
    dwh := fun cfg hc => WalU.walU_dirWHard_specErr errReadable ℓ L hL ?_ cfg hc.2
    oh := fun cfg hc hU γw bkl =>
      WalU.walU_openHard config.ServerConfig.wp_WALDir zap.Logger.wp_Fatal zap.Logger.wp_Info zap.wp_Error
        raftpb.SnapshotMetadata.wp_GetIndexCC raftpb.SnapshotMetadata.wp_GetTermCC srvWalOpen_linked
        srvWalReadAll_linked srvWalClose_linked srvWalRepair_linked srvWalRepairHeld_linked srvWalDrop_linked
        wp_unmarshalWALMetadata (memberWalLoc (memberNameD d i)) cfg hc.2 hU
        (WalU.walU_openHardStop config.ServerConfig.wp_WALDir zap.Logger.wp_Fatal zap.Logger.wp_Info zap.wp_Error
          raftpb.SnapshotMetadata.wp_GetIndexCC raftpb.SnapshotMetadata.wp_GetTermCC srvWalOpen_linked
          srvWalReadAll_linked srvWalClose_linked srvWalRepair_linked srvWalRepairHeld_linked
          (memberWalLoc (memberNameD d i)) cfg) γw bkl
    rm := fun cfg hc => dataU.removeBackendDurably_holdsB u im sameImage p L cfg hc.1.symm
      hne wp_removeBackendDurably (seamLbStar c d i L)
    bb := fun cfg hc => dataU.bootstrapBackend_freshWalkErr u im sameImage p L lw γl gr γs (seamLbStar c d i L)
      errReadable cfg hc.1.symm rfl (fun _ _ _ h1 h2 => Eq.trans h1 h2)
      (by change 2^48 - 1 + 7 + bootWB ≤ backend.wbInit; decide) (by trivial) hT hR schema.wp_ValidateRd
    sn := fresh_snapshot_fdb c d bl i a L
    td := fun cfg hc => dataU.touchData_holdsBErr errReadable u im sameImage p L cfg hc.1.symm
      (walfs.fileutil.wp_TouchDirAllErr (hG := (⟨G, atCtx L⟩ : HeapGS .hasLC etcdDistGF)) errReadable) (seamLbStar c d i L)
    tm := fun cfg hc => dataU.touchMember_holdsBErr errReadable u im sameImage p L cfg hc.1.symm
      (walfs.fileutil.wp_TouchDirAllErr (hG := (⟨G, atCtx L⟩ : HeapGS .hasLC etcdDistGF)) errReadable) (seamLbStar c d i L)
    fin := fun cfg _ => dataU.Finalize_freshWalkErr errReadable u im sameImage p L lw γl gr γs (seamLbStar c d i L) cfg
      membership.wp_ValidateMaxLearnerConfigRd
    close := dataU.backendClose_freshWalk u im sameImage p L lw γl gr γs (seamLbStar c d i L)
    snapIs := fun cfg hc => dataU.snapIs_holdsB u im sameImage p L cfg hc.1.symm (seamLbStar c d i L)
    em := skelK_IF_removed cl
    di := skelK_IF_discard cl
    op := skelK_IF_open cl
    pi := skelK_IF_preImage cl
    wn := WalU.walU_isNone ℓ L hL _ wal_dataB_mask
    cert := by
      intro γd
      simp only [memberFreshWriter, freshWalkData, FDB]
      iintro H
      isplitl [H]; · iexact H
      itrivial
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
  · intro _ _ _ _
    exact walfs.wal.wp_DiscardErr errReadable walSrvMr
  · intro _ _ _
    exact walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_IsDirWriteableErr errReadable

/-- **`bootstrap` at a first start returns an error that can be read** (`fresh_walkWriter` at `errReadable`). -/
theorem fresh_walkWriterRd [π : NetProtoGS] (lw γl gr : GName) (γs : srvApi.KVSNames) (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hNTT : transport.NewTimeoutTransport.specReadable (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) :
    bootstrap.specFreshErr transport.tlsNone (errReadable (hG := ⟨G, atCtx L⟩)) (memberFreshWriter c d bl i a lw γl gr γs) L := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro _ _
  exact bootstrap.specFreshErr_holds _ L transport.tlsNone errReadable errReadable errAny_errReadable
    (fresh_walkHypsRd c d bl i a lw γl gr γs L hL ht hb hNTT)

/-- `fresh_callWriter` with readable errors: what the guarded `NewServer` takes. -/
theorem fresh_callWriterRd [π : NetProtoGS] (lw γl : GName) (γkv : srvApi.KVSNames) (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hNTT : transport.NewTimeoutTransport.specReadable (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) :
    fresh_callWriter.specErr c d bl i a transport.tlsNone (errReadable (hG := ⟨G, atCtx L⟩)) lw γl γkv L :=
  fresh_callWriter_ofWalk c d bl i a transport.tlsNone _ lw γl γkv L ht hb
    (fun gr => fresh_walkWriterRd c d bl i a lw γl gr γkv L hL ht hb hNTT)

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel

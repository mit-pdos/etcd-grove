module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingApplyAllLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RunCrFreshLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartCallerLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartPinnedLinked
@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

namespace X04
section rows
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

abbrev incomingTMt (fresh : Bool) (lw : GName) (IrB : Option Nat → backend.BNames → IProp GF)
    (QB : Option Nat → backend.BNames → w64 → IProp GF) : Cluster → Option Nat → TMFam GF :=
  fun cl tag => incomingTM fresh cl tag lw (IrB tag) (QB tag)

abbrev incomingTMht (fresh : Bool) (lw : GName) (IrB : Option Nat → backend.BNames → IProp GF)
    (QB : Option Nat → backend.BNames → w64 → IProp GF) : Cluster → Option Nat → ApplyNames → TMFam GF :=
  fun cl tag => heldClaimRow (incomingMeta fresh cl tag lw) lw (IrB tag) (QB tag)
end rows
end X04

section memberPin
open Iris.ProgramLogic Robustness Net etcdstart github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
open WalKeepR

open mvcc.api (mvccLeases)
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 6000000
variable (L : GooseLocalGS etcdDistGF)

open Perennial.EtcdGrove.Robust
open _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org
set_option maxHeartbeats 12000000 in
/-- The selected snapshot job. Only the incoming generation has trivial
additional predicates. The previous generation retains its idle and held rows. -/
theorem applyAll_snapSelected [HasExt reflectExt] (fresh : Bool) (key : Option GName) [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions] :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat)
    (γdPin γf p γil gBoot : GName) (owner : Option GName) (δ : ApplyNames)
    (hSnap : backend.backend.Snapshot.spec (GF := etcdDistGF) (hG := hG))
    (Mpin : SrvLent etcdDistGF)
    (hLA : pinModeOk L cn dep bl i γdPin γf owner δ p key Mpin)
    (hHn : Mpin.Hn = floorNz γf)
    (hreg : ∀ s γr nid c0, Mpin.Mem s γr nid c0 →
      ∃ r, γr.raft.raft = { (memberDataNU cn dep bl i).γ with reg := r })
    (lw : GName) (IrB : Option Nat → backend.BNames → IProp etcdDistGF)
    (QB : Option Nat → backend.BNames → w64 → IProp etcdDistGF)
    (hIr : ∀ j, IrB (some j) = fun _ => iprop(True))
    (hQ : ∀ j, QB (some j) = fun _ _ => iprop(True)),
    ∀ tag : Option Nat, EtcdServer.applyAll.specSnapM (GF := etcdDistGF) (hG := hG) (some Mpin.forInstall) (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) (some (1 : Qp).half.half) (incomingCIP fresh gBoot lw)
      (hookWithNames δ (crHookAt (incomingTrip fresh lw) (1 : Qp).half.half)) (incomingTMt fresh lw IrB QB) tag srvRtCert
      (crRestartRow p lw hSnap).be crRestartChan (incomingTMht fresh lw IrB QB) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cn dep bl i γdPin γf p γil gBoot owner δ hSnap Mpin hLA hHn hreg lw IrB QB hIr hQ tag
  intro s γ ci TM E ρ γr k0 b ep ap es sn sv rac nc st ai at0 a t cs x A mst γs γp γnc w nid nk q γn rt n
    sa ag r0 rtm hMem hcI hrtP hany hag hgi hi61 hboot hAL hcia hpg hpeers hr0bk hraft hc0 hch hlog0 hγn hnI hbase hns
  obtain ⟨hMem, hremote⟩ := hMem
  obtain ⟨reg, hrPin⟩ := hreg s γr nid γn.commit0 hMem
  iintro %Φ ⟨Hpkg, Hrtm, #Hsrv, Hsa, Hnid, Hes, Hesl, Hsnf, Hsnv, Hcert, Hncf, Hnc2, Hnr0,
    Hracf, Hracc, Hrtf, HreplayField, Hrt, Hmerge, Hcursor, HbootField, Hai, Hat, Hcs, Hss, Hst, Hbe,
    Happ, Hlr, Hgr, Hrdk, Hbr, HKV, Hao, Hlog, HW, HWA, Hka, HRS, HAR, Hkv, HwalT, Hso, -, Hraise, HRtC⟩ HΦ
  icases (srvApplyKVM_atWriter (SnapshotRow.guarded p hSnap) lw s E ρ.wait γ ρ.lw x sa
    (crRestartChan γ ρ.lw)).1 $$ HKV with ⟨%hlw, HKV⟩
  subst lw
  let To := incomingTMt fresh ρ.lw IrB QB γr.raft.raft.cl tag
  let Th := incomingTMht fresh ρ.lw IrB QB γr.raft.raft.cl tag
  let Pr := (savedWriterPr (GF := etcdDistGF)).P γr γr.raft.raft.boot.length γ.ph.ls
  let CIP := incomingCIP (GF := etcdDistGF) fresh gBoot ρ.lw γr.raft.raft.cl
  let Hk := crHookAt (GF := etcdDistGF) (incomingTrip fresh ρ.lw) (1 : Qp).half.half
  imod isServerM_selCr_stage s γ ci TM E ρ γr γil k0 (fun _ => iprop(True)) Pr CIP
    (hookWithNames δ Hk) To Th $$ Hsrv with %hs
  rw [selCrLink_on γil γr k0 ρ.lw hs]
  let Lk := crLink (GF := etcdDistGF) γr ρ.lw γr.raft.raft.boot.length γil
  icases (isServerM_withNames δ s γ ci TM E ρ γr (fun _ => iprop(True)) Lk Pr CIP Hk To Th).1
    $$ Hsrv with ⟨%hγPin, Hsrv0⟩
  have hOn : storage.BackendHooks.OnPreCommitUnsafe.specGH (GF := etcdDistGF) :=
    storage.BackendHooks.OnPreCommitUnsafe.wp_proofGH schema.wp_MustUnsafeSaveConfStateToBackend
      backend.batchTxBuffered.wp_UnsafePut schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
  have hwp := applyAll_snapPinned L fresh key cn dep bl i γdPin γf p γil gBoot owner δ hSnap
    mvcc.api.mvccApi_mvccState_reachable_law_holds wp_IsEmptySnap EtcdServer.wp_Logger zap.Logger.wp_Info
    EtcdServer.wp_loadLeaseClaim EtcdServer.wp_leaseDemote backend.backend.wp_ReadTx backend.readTx.wp_RLock
    backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange zap.wp_Uint64 raftpb.SnapshotMetadata.wp_GetIndex
    raftpb.SnapshotMetadata.wp_GetTerm storage.wp_OpenSnapshotBackendInGH hOn consistentIndex.wp_UnsafeSave
    backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange schema.bucket.wp_ID schema.bucket.wp_Name
    schema.bucket.wp_IsSafeRangeBucket mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_shapes_law
    mvcc.api.mvccApi_mvccW_alloc_law_holds mvcc.api.mvccApi_mvccBackend_join_law_holds (fun D => lease.lessor.Recover.wp_proofDomain D lease.lessor.wp_initAndRecover)
    backend.backend.wp_SetTxPostLockInsideApplyHook consistentIndex.wp_ConsistentIndex schema.wp_NewAlarmBackend
    schema.wp_NewAuthBackend schema.wp_NewMembershipBackend backend.backend.wp_Close membership.RaftCluster.wp_Recover
    rafthttp.Transport.wp_RemoveAllPeers rafthttp.Transport.wp_AddPeer EtcdServer.wp_MemberID
    membership.RaftCluster.wp_MembersMem EtcdServer.wp_NewUberApplier lease.lessor.wp_GetLease
    lease.lessor.wp_Attach lease.lessor.wp_Detach lease.lessor.wp_SetRangeDeleter lease.lessor.wp_Lookup
    lease.lessor.wp_GrantDomain lease.lessor.wp_Checkpoint lease.Lease.wp_TTL lease.lessor.wp_RevokeDomain
    EtcdServer.wp_Leader EtcdServer.wp_Term EtcdServer.wp_ForceSnapshot v3alarm.AlarmStore.wp_Get
    auth.authStore.wp_Recover traceutil.wp_TODO EtcdServer.wp_applyEntries.2 EtcdServer.wp_Backend
    backend.wp_VerifyBackendConsistency EtcdServer.wp_snapshotIfNeededAndCompactRaftLog.2 raftpb.Message.wp_GetTerm
    (EtcdServer.createMergedSnapshotMessage.caughtUp_of_spec EtcdServer.wp_createMergedSnapshotMessage)
    EtcdServer.wp_sendMergedSnap raftpb.Message.wp_GetTo EtcdServer.wp_ReportSnapshot
    mvcc.api.mvccApi_mvccImage_snapshot_law_holds mvcc.api.mvccApi_mvccBackend_excl_law_holds
    storage.BackendHooks.wp_OnPreCommitUnsafe consistentIndex.wp_SetRaftTerm Mpin hLA hHn To Th
    s γ ci TM E ρ γr k0 b ep ap es sn sv rac nc st ai at0 a t cs x A mst γs γp γnc w nid nk q γn rt n sa ag r0 rtm
    reg hrPin hγPin hMem hremote hcI hrtP hany hag hgi hi61 hboot hAL hcia hpg hpeers hr0bk hraft hc0 hch hlog0 hγn hnI hbase hns
  iapply hwp $$ [Hpkg Hrtm Hsrv0 Hsa Hnid Hes Hesl Hsnf Hsnv Hcert Hncf Hnc2 Hnr0 Hracf Hracc Hrtf
    HreplayField Hrt Hmerge Hcursor HbootField Hai Hat Hcs Hss Hst Hbe Happ Hlr Hgr Hrdk Hbr HKV Hao
    Hlog HW HWA Hka HRS HAR Hkv HwalT Hso Hraise HRtC]
  · iframe Hpkg Hrtm Hsa Hnid Hes Hesl Hsnf Hsnv Hcert Hncf Hnc2 Hnr0 Hracf Hracc Hrtf
      HreplayField Hrt Hmerge Hcursor HbootField Hai Hat Hcs Hss Hst Hbe Happ Hlr Hgr Hrdk Hbr Hao
      Hlog HW HWA Hka HRS HAR Hkv Hraise HRtC
    isplitl [Hsrv0]; · iExactEq Hsrv0; rfl
    isplitl [HKV]; · iExactEq HKV; rfl
    isplitl [HwalT]; · iExactEq HwalT; rfl
    iExactEq Hso; rfl
  iintro !> ⟨%γ', %TM', %E', %b', %st', %A', %cs', %hsucc, Hrtm, Hcur, Hboot, Hsrv', Hrest⟩
  iapply HΦ
  iexists γ', TM', E', b', st', A', cs'
  isplitr; · ipureintro; exact hsucc
  iframe Hrtm Hcur Hboot
  simp only [crRestartRow, SnapshotRow.atWriter_be, incomingTMt, incomingTMht, hIr, hQ]
  rw [hIr (uint.nat sv.Metadata'.Index'), hQ (uint.nat sv.Metadata'.Index')]
  isplitl [Hsrv']
  · iapply (isServerM_withNames δ s γ' ci TM' E' ρ γr (fun _ => iprop(True)) Lk
      (savedWriterPr.P γr γr.raft.raft.boot.length γ'.ph.ls) CIP Hk
      (incomingTM fresh γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')) ρ.lw
        (fun _ => iprop(True)) (fun _ _ => iprop(True)))
      (heldClaimRow (incomingMeta fresh γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')) ρ.lw) ρ.lw
        (fun _ => iprop(True)) (fun _ _ => iprop(True)))).2
    isplitr; · ipureintro; exact beSucc_withNames hγPin hsucc
    iExactEq Hsrv'; rfl
  iExactEq Hrest; rfl

/-- The member's restart seam gives the pinned store, the floor, and the
raft names up to the registry allocated during startup. -/
theorem applyAll_snapRestartPinned [HasExt reflectExt] [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions] :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat) (π : NetProtoGS) (a : Inputs)
    (γw γd γf p γil gBoot ρw : GName) (δ : ApplyNames) (s : Loc) (c0 : Nat)
    (hSnap : backend.backend.Snapshot.spec (GF := etcdDistGF) (hG := hG))
    (lw : GName) (IrB : Option Nat → backend.BNames → IProp etcdDistGF)
    (QB : Option Nat → backend.BNames → w64 → IProp etcdDistGF)
    (hIr : ∀ j, IrB (some j) = fun _ => iprop(True))
    (hQ : ∀ j, QB (some j) = fun _ _ => iprop(True)),
    let Mpin := (memberRestartPinnedSeam cn dep bl i π a L γw γd γf δ ρw p).modeAt s c0
    ∀ tag : Option Nat, EtcdServer.applyAll.specSnapM (GF := etcdDistGF) (hG := hG) (some Mpin.forInstall) (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) (some (1 : Qp).half.half) (ciSavedAt gBoot)
      (hookWithNames δ (crHookAt srvCITriple (1 : Qp).half.half)) (crRestartTMt lw IrB QB) tag srvRtCert
      (crRestartRow p lw hSnap).be crRestartChan (crRestartTMht lw IrB QB) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cn dep bl i π a γw γd γf p γil gBoot ρw δ s c0 hSnap lw IrB QB hIr hQ Mpin
  exact applyAll_snapSelected L false none cn dep bl i γd γf p γil gBoot (some ρw) δ hSnap Mpin
    (pinModeOk_legacy L cn dep bl i γd γf (some ρw) δ p Mpin
      (memberRestartPinned_memOkSI cn dep bl i π a L γw γd γf δ ρw p s c0))
    rfl (fun _ _ _ _ h => h.2.2.1) lw IrB QB hIr hQ

/-- The member's fresh seam gives the pinned store, the floor, and the
raft names up to the registry allocated during startup. -/
theorem applyAll_snapFreshPinned [HasExt reflectExt] [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions] :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat) (π : NetProtoGS) (a : Inputs)
    (γw γd γf p γil gBoot : GName) (δ : ApplyNames) (s : Loc) (c0 : Nat)
    (hSnap : backend.backend.Snapshot.spec (GF := etcdDistGF) (hG := hG))
    (lw : GName) (IrB : Option Nat → backend.BNames → IProp etcdDistGF)
    (QB : Option Nat → backend.BNames → w64 → IProp etcdDistGF)
    (hIr : ∀ j, IrB (some j) = fun _ => iprop(True))
    (hQ : ∀ j, QB (some j) = fun _ _ => iprop(True)),
    let Mpin := (memberPinnedSeam cn dep bl i π a L γw γd γf δ p).modeAt s c0
    ∀ tag : Option Nat, EtcdServer.applyAll.specSnapM (GF := etcdDistGF) (hG := hG) (some Mpin.forInstall) (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) (some (1 : Qp).half.half) (ciSavedFreshAt gBoot lw)
      (hookWithNames δ (crHookAt (freshCITriple lw) (1 : Qp).half.half)) (crFreshTMt lw IrB QB) tag srvRtCert
      (crRestartRow p lw hSnap).be crRestartChan (crFreshTMht lw IrB QB) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cn dep bl i π a γw γd γf p γil gBoot δ s c0 hSnap lw IrB QB hIr hQ Mpin
  exact applyAll_snapSelected L true none cn dep bl i γd γf p γil gBoot none δ hSnap Mpin
    (pinModeOk_legacy L cn dep bl i γd γf none δ p Mpin
      (memberPinned_memOkSI cn dep bl i π a L γw γd γf δ p s c0))
    rfl (fun _ _ _ _ h => h.2.2.1) lw IrB QB hIr hQ

/-- The live member's restart seam gives the pinned store, the floor, and the
raft names up to the registry allocated during startup. -/
theorem applyAll_snapRestartPinnedLive [HasExt reflectExt] [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions] :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat) (π : NetProtoGS) (a : Inputs)
    (γw γd γf p γil gBoot ρw : GName) (δ : ApplyNames) (s : Loc) (c0 : Nat) (key : GName)
    (hSnap : backend.backend.Snapshot.spec (GF := etcdDistGF) (hG := hG))
    (lw : GName) (IrB : Option Nat → backend.BNames → IProp etcdDistGF)
    (QB : Option Nat → backend.BNames → w64 → IProp etcdDistGF)
    (hIr : ∀ j, IrB (some j) = fun _ => iprop(True))
    (hQ : ∀ j, QB (some j) = fun _ _ => iprop(True)),
    let Mpin := memberPinModeFor cn dep bl i π a L γw γd γf (some ρw) δ p s c0 key (pinSlot L cn dep bl i γd γf key)
    ∀ tag : Option Nat, EtcdServer.applyAll.specSnapM (GF := etcdDistGF) (hG := hG) (some Mpin.forInstall) (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) (some (1 : Qp).half.half) (ciSavedAt gBoot)
      (hookWithNames δ (crHookAt srvCITriple (1 : Qp).half.half)) (crRestartTMt lw IrB QB) tag srvRtCert
      (crRestartRow p lw hSnap).be crRestartChan (crRestartTMht lw IrB QB) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cn dep bl i π a γw γd γf p γil gBoot ρw δ s c0 key hSnap lw IrB QB hIr hQ Mpin
  exact applyAll_snapSelected L false (some key) cn dep bl i γd γf p γil gBoot (some ρw) δ hSnap Mpin
    (pinModeOk_live L cn dep bl i π a γw γd γf (some ρw) δ p s c0 key)
    rfl (fun _ _ _ _ h => h.2.2.1) lw IrB QB hIr hQ

/-- The live member's fresh seam gives the pinned store, the floor, and the
raft names up to the registry allocated during startup. -/
theorem applyAll_snapFreshPinnedLive [HasExt reflectExt] [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions] :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat) (π : NetProtoGS) (a : Inputs)
    (γw γd γf p γil gBoot : GName) (δ : ApplyNames) (s : Loc) (c0 : Nat) (key : GName)
    (hSnap : backend.backend.Snapshot.spec (GF := etcdDistGF) (hG := hG))
    (lw : GName) (IrB : Option Nat → backend.BNames → IProp etcdDistGF)
    (QB : Option Nat → backend.BNames → w64 → IProp etcdDistGF)
    (hIr : ∀ j, IrB (some j) = fun _ => iprop(True))
    (hQ : ∀ j, QB (some j) = fun _ _ => iprop(True)),
    let Mpin := memberPinModeFor cn dep bl i π a L γw γd γf none δ p s c0 key (pinSlot L cn dep bl i γd γf key)
    ∀ tag : Option Nat, EtcdServer.applyAll.specSnapM (GF := etcdDistGF) (hG := hG) (some Mpin.forInstall) (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) (some (1 : Qp).half.half) (ciSavedFreshAt gBoot lw)
      (hookWithNames δ (crHookAt (freshCITriple lw) (1 : Qp).half.half)) (crFreshTMt lw IrB QB) tag srvRtCert
      (crRestartRow p lw hSnap).be crRestartChan (crFreshTMht lw IrB QB) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cn dep bl i π a γw γd γf p γil gBoot δ s c0 key hSnap lw IrB QB hIr hQ Mpin
  exact applyAll_snapSelected L true (some key) cn dep bl i γd γf p γil gBoot none δ hSnap Mpin
    (pinModeOk_live L cn dep bl i π a γw γd γf none δ p s c0 key)
    rfl (fun _ _ _ _ h => h.2.2.1) lw IrB QB hIr hQ

end X04
end memberPin
end Perennial.EtcdGrove.etcd_dist.Skel

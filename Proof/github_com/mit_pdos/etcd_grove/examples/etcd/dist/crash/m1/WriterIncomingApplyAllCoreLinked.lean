module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingSnapLawLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreezeLawsLinked
@[expose] public section
set_option linter.unusedSectionVars false
-- (perf, 2026-12-16) the unused-variables linter walked this file's long proofs for seconds on the build's critical path
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

namespace X04
section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

theorem incomingCIP_srvCIP [HasExt reflectExt] (fresh : Bool) (g lw : GName) (cl : Cluster)
    (greg gdn : GName) (k tm rt : w64) :
    incomingCIP (GF := GF) fresh g lw cl greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt := by
  cases fresh
  · simp only [incomingCIP, Bool.false_eq_true, ↓reduceIte]
    iunfold ciSavedAt
    iintro ⟨Hcip, -⟩
    iexact Hcip
  · exact ciSavedFreshAt_srvCIP g lw cl greg gdn k tm rt

theorem incomingTM_obs [HasExt reflectExt] (fresh : Bool) (cl : Cluster) (r : Option Nat) (lw : GName)
    (IrB : BNames → IProp GF) (QB : BNames → w64 → IProp GF) :
    tmObsLaw (GF := GF) cl (incomingTM fresh cl r lw IrB QB) := by
  cases fresh
  · exact rtClaimRow_obs cl r lw IrB QB
  · exact freshClaimRow_obs cl r lw IrB QB

theorem incomingTM_freezeH [HasExt reflectExt] (fresh : Bool) (cl : Cluster) (r : Option Nat) (lw g : GName)
    (IrB : BNames → IProp GF) (QB : BNames → w64 → IProp GF)
    (hQ : ∀ γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB γ a ==∗ QB γ b)) :
    tmFreezeLawH (GF := GF) (hG := hG) cl (incomingTM fresh cl r lw IrB QB) (incomingCIP fresh g lw cl)
      (heldClaimRow (incomingMeta fresh cl r lw) lw IrB QB) := by
  cases fresh
  · exact rtClaimRow_freezeH cl r lw g IrB QB hQ
  · exact freshClaimRow_freezeH cl r lw g IrB QB hQ

/-- A legacy reader borrows the path. The live writer keeps the cell while
the persistent directory pin alone justifies taking the saved snapshot. -/
abbrev incomingTake (T : IProp GF) (P : BNames → IProp GF) (key : Option GName)
    (s : Loc) (S : SrvStore GF) (c0 : Nat) : Prop :=
  ∀ (γbe γlv : GName) (γB : BNames) (i J : Fs.Ino) (ai j : w64), uint.nat ai < uint.nat j → c0 < uint.nat j →
    ⊢ £ 1 -∗ £ 1 -∗ S.Tk γB i J ai -∗ snapSaved S.γsd j -∗
      incomingPath T P s γbe γlv S.dd J key γB -∗
      |NC={⊤}=> incomingPath T P s γbe γlv S.dd J key γB ∗ ∃ (Dj : Data) (js isrc : Fs.Ino), S.Tkn i J j Dj ∗ □ S.img j Dj ∗
        storage.snapHeldQ (snap.snapDBPath (config.snapDirOf S.dd) j) (1 : Qp).half js
          (fun i' => iprop(⌜i' = isrc⌝)) iprop(True)

theorem incomingTake_of_pinned (T : IProp GF) (P : BNames → IProp GF) (k : GName)
    (s : Loc) (S : SrvStore GF) (c0 : Nat) (ht : SrvStore.takePinned S c0) :
    incomingTake T P (some k) s S c0 := by
  intro γbe γlv γB i J ai j haj hc
  iintro Hlc Hlc2 Htk #Hsv Hpath Hnc
  isimp only [incomingPath, liveSlot] at Hpath
  icases Hpath with ⟨#Hdir, Hcell⟩
  imod ht γB i J ai j haj hc $$ Hlc Hlc2 Htk Hsv Hdir Hnc with ⟨Hnc, Hpost⟩
  imodintro
  simp only [incomingPath, liveSlot]
  iframe Hnc Hdir Hcell Hpost

end laws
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
/-- The same selected store drives taking and installing a snapshot.
The choice of live slot is fixed for the lifetime of the server. -/
abbrev pinModeOk (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat)
    (γdPin γf : GName) (owner : Option GName) (δ : ApplyNames) (p : GName)
    (key : Option GName) (Mpin : SrvLent etcdDistGF) : Prop :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  ∀ (s : Loc) (γr : ReadNames) (nid : w64) (c0 : Nat), Mpin.Mem s γr nid c0 →
    ∃ ic : Cluster → Prop,
    let S := memberPinStore cn dep bl i L γdPin γf owner δ ic p key
    SrvLentAtEq Mpin.Tk Mpin.Rm Mpin.Cb s γr nid S ∧
    incomingTake (pinTemp L cn dep bl i) (pinPermit L cn dep bl i γdPin γf key) key s S c0 ∧
    S.icLaw γr.raft.raft.cl ∧ Mpin.dfSlot = key.map (pinSlot L cn dep bl i γdPin γf)

theorem pinModeOk_legacy (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat)
    (γdPin γf : GName) (owner : Option GName) (δ : ApplyNames) (p : GName)
    (Mpin : SrvLent etcdDistGF) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    Mpin.memOkSI (fun S => ∃ ic : Cluster → Prop, S = memberPinStore cn dep bl i L γdPin γf owner δ ic p) →
    pinModeOk L cn dep bl i γdPin γf owner δ p none Mpin := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro hLA s γr nid c0 hMem
  obtain ⟨S, ⟨hEq, htake, ⟨ic, rfl⟩⟩, hic, hdfSlot⟩ := hLA s γr nid c0 hMem
  exact ⟨ic, hEq, fun _ _ => htake, hic, hdfSlot⟩

theorem pinModeOk_live (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat)
    (π : NetProtoGS) (a : Inputs) (γw γd γf : GName) (owner : Option GName)
    (δ : ApplyNames) (p : GName) (s0 : Loc) (c0 : Nat) (k : GName) :
    pinModeOk L cn dep bl i γd γf owner δ p (some k)
      (memberPinModeFor cn dep bl i π a L γw γd γf owner δ p s0 c0 k (pinSlot L cn dep bl i γd γf k)) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro s γr nid j hMem
  obtain ⟨heq, ht, hic⟩ := memberPin_storeFor cn dep bl i π a L γw γd γf owner δ p s0 c0 k
    (pinSlot L cn dep bl i γd γf k) s γr nid j hMem
  exact ⟨fun cl => cl = cn.γ.cl, heq, incomingTake_of_pinned _ _ k s _ j ht, hic, rfl⟩

/-- Applying a snapshot at a pinned member. The preceding generation may
have a different metadata family from that of the new writer. -/
abbrev applyAllPinnedLaw (fresh : Bool) (key : Option GName) [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions] : Prop :=
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat)
    (γdPin γf p γil gBoot : GName) (owner : Option GName) (δ : ApplyNames)
    (hSnap : backend.backend.Snapshot.spec (GF := etcdDistGF) (hG := hG))
    (Hr : mvcc.api.mvccState_reachable.law (GF := etcdDistGF))
    (hIES : IsEmptySnap.spec (GF := etcdDistGF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := etcdDistGF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := etcdDistGF) (hG := hG))
    (hLLC : EtcdServer.loadLeaseClaim.spec (GF := etcdDistGF) (hG := hG))
    (hLD : EtcdServer.leaseDemote.spec (GF := etcdDistGF) (hG := hG))
    (hRTx : backend.backend.ReadTx.spec (GF := etcdDistGF) (hG := hG))
    (hrRL : backend.readTx.RLock.spec (GF := etcdDistGF) (hG := hG))
    (hrRU : backend.readTx.RUnlock.spec (GF := etcdDistGF) (hG := hG))
    (hrUR : backend.readTx.UnsafeRange.spec (GF := etcdDistGF) (hG := hG))
    (hU64 : zap.Uint64.spec (GF := etcdDistGF) (hG := hG))
    (hGI : raftpb.SnapshotMetadata.GetIndex.spec (GF := etcdDistGF) (hG := hG))
    (hGT : raftpb.SnapshotMetadata.GetTerm.spec (GF := etcdDistGF) (hG := hG))
    (hOSB : storage.OpenSnapshotBackend.specInGH (GF := etcdDistGF) (hG := hG))
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.specGH (GF := etcdDistGF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := etcdDistGF) (hG := hG))
    (hPut : backend.batchTxBuffered.UnsafePut.spec (GF := etcdDistGF) (hG := hG))
    (hBUR : backend.batchTxBuffered.UnsafeRange.spec (GF := etcdDistGF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := etcdDistGF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := etcdDistGF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := etcdDistGF) (hG := hG))
    (Hp : mvcc.api.persistent.law (GF := etcdDistGF)) (hsh : mvcc.api.shapes.law (GF := etcdDistGF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := etcdDistGF))
    (hj : mvcc.api.mvccBackend_join.law (GF := etcdDistGF))
    (hLR : ∀ D, lease.lessor.Recover.specDomain (GF := etcdDistGF) (hG := hG) D)
    (hSTP : backend.backend.SetTxPostLockInsideApplyHook.spec (GF := etcdDistGF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := etcdDistGF) (hG := hG))
    (hNAB : schema.NewAlarmBackend.spec (GF := etcdDistGF) (hG := hG))
    (hNAuB : schema.NewAuthBackend.spec (GF := etcdDistGF) (hG := hG))
    (hNMB : schema.NewMembershipBackend.spec (GF := etcdDistGF) (hG := hG))
    (hClose : backend.backend.Close.spec (GF := etcdDistGF) (hG := hG))
    (hCRec : membership.RaftCluster.Recover.spec (GF := etcdDistGF) (hG := hG))
    (hRAP : rafthttp.Transport.RemoveAllPeers.spec (GF := etcdDistGF) (hG := hG))
    (hAP : rafthttp.Transport.AddPeer.spec (GF := etcdDistGF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := etcdDistGF) (hG := hG))
    (hMembers : membership.RaftCluster.Members.specMem (GF := etcdDistGF) (hG := hG))
    (hNUA : EtcdServer.NewUberApplier.spec (GF := etcdDistGF) (hG := hG))
    (hGL : lease.lessor.GetLease.spec (GF := etcdDistGF) (hG := hG))
    (hAt : lease.lessor.Attach.spec (GF := etcdDistGF) (hG := hG))
    (hDt : lease.lessor.Detach.spec (GF := etcdDistGF) (hG := hG))
    (hSRD : lease.lessor.SetRangeDeleter.spec (GF := etcdDistGF) (hG := hG))
    (hLk : lease.lessor.Lookup.spec (GF := etcdDistGF) (hG := hG))
    (hGrant : lease.lessor.Grant.specDomain (GF := etcdDistGF) (hG := hG))
    (hCk : lease.lessor.Checkpoint.spec (GF := etcdDistGF) (hG := hG))
    (hTTL : lease.Lease.TTL.spec (GF := etcdDistGF) (hG := hG))
    (hRv : lease.lessor.Revoke.specDomain (GF := etcdDistGF) (hG := hG))
    (hLead : EtcdServer.Leader.spec (GF := etcdDistGF) (hG := hG))
    (hTerm : EtcdServer.Term.spec (GF := etcdDistGF) (hG := hG))
    (hFS : EtcdServer.ForceSnapshot.spec (GF := etcdDistGF) (hG := hG))
    (hAG : v3alarm.AlarmStore.Get.spec (GF := etcdDistGF) (hG := hG))
    (hRec : auth.authStore.Recover.spec (GF := etcdDistGF) (hG := hG))
    (hTODO : traceutil.TODO.spec (GF := etcdDistGF) (hG := hG))
    (hAE : EtcdServer.applyEntries.specNil (GF := etcdDistGF) (hG := hG))
    (hBk : EtcdServer.Backend.spec (GF := etcdDistGF) (hG := hG))
    (hV : backend.VerifyBackendConsistency.spec (GF := etcdDistGF) (hG := hG))
    (hSINC : EtcdServer.snapshotIfNeededAndCompactRaftLog.specNoop (GF := etcdDistGF) (hG := hG))
    (hMsgGT : raftpb.Message.GetTerm.spec (GF := etcdDistGF) (hG := hG))
    (hCM : EtcdServer.createMergedSnapshotMessage.specCaughtUp (GF := etcdDistGF) (hG := hG))
    (hSMS : EtcdServer.sendMergedSnap.spec (GF := etcdDistGF) (hG := hG))
    (hGTo : raftpb.Message.GetTo.spec (GF := etcdDistGF) (hG := hG))
    (hRSn : EtcdServer.ReportSnapshot.spec (GF := etcdDistGF) (hG := hG))
    (hImg : mvcc.api.mvccImage_snapshot.law (GF := etcdDistGF) (hG := hG))
    (hx : mvcc.api.mvccBackend_excl.law (GF := etcdDistGF))
    (hOnPlain : storage.BackendHooks.OnPreCommitUnsafe.spec (GF := etcdDistGF) (hG := hG))
    (hSRT : consistentIndex.SetRaftTerm.spec (GF := etcdDistGF) (hG := hG))
    (Mpin : SrvLent etcdDistGF)
    (hLA : pinModeOk L cn dep bl i γdPin γf owner δ p key Mpin)
    (hHn : Mpin.Hn = floorNz γf)
    (TMo : TMFam etcdDistGF) (TMoh : ApplyNames → TMFam etcdDistGF)
    (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp etcdDistGF) (E : apply.AEnv etcdDistGF)
    (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (b : GoInterface) (ep ap : Loc) (es : GoSlice) (sn : Loc)
    (sv : SnapshotM) (rac nc : GoChan) (st : ApplyState) (ai at0 a t : w64) (cs : Loc)
    (x : apply.ApplyKV) (A : List EntryModel) (mst : Loc) (γs : MemStorNames) (γp : WTNames)
    (γnc : NotifyNames) (w : Nat) (nid : w64) (nk : GName) (q : Qp) (γn : RNNames etcdDistGF) (rt : w64) (n : Nat)
    (sa : auth.AuthState)
    (g : w64) (r0 : apply.RestM) (rtm : w64)
    (reg : GName) (hrPin : γr.raft.raft = { (memberDataNU cn dep bl i).γ with reg := reg })
    (hγPin : γ = δ.withPh γ.ph),
    Mpin.Mem s γr nid γn.commit0 →
    (∀ id, γr.raft.raft.cl.leaderIds ≠ GMap.listToSet [id]) →
    γn.commit0 < uint.nat sv.Metadata'.Index' →
    rtMax rtm rt ≠ W64 0 →
    E.authMode ≠ .any →
    uint.Z ai ≤ uint.Z g → uint.Z g < uint.Z sv.Metadata'.Index' →
    uint.Z sv.Metadata'.Index' < 2 ^ 61 →
    (γr.raft.raft.boot.length : Int) ≤ uint.Z sv.Metadata'.Index' →
    uint.Z g = A.length → uint.Z (ciEff γ st.k) ≤ uint.Z g →
    uint.Z st.p ≤ uint.Z g →
    (∀ k, (r0.mem !! k).map apply.MemberM.peerURLs =
      ((restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).mem !! k).map apply.MemberM.peerURLs) →
    r0.bk = (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk →
    γr.raft = ⟨γr.raft.raft, [], W64 0⟩ → γr.kv.c0 = W64 0 →
    γr.kv.ch0 = apply.alarmChain E.authOn false false → γr.kv.log0 = [[], []] →
    γn.node = γr.raft.raft → uint.nat sv.Metadata'.Index' = n → γn.snap0 ≤ n →
    ¬ clusterNoSnap γr.raft.raft.cl →
    let links := fun (r : ReadNames) (_ : Nat) lw => crLink (GF := etcdDistGF) r lw r.raft.raft.boot.length γil
    let prsW := fun (r : ReadNames) (_ : Nat) ls => srvPrI (GF := etcdDistGF) r r.raft.raft.boot.length ls
    let qo := some (1 : Qp).half.half
    let CIPc := incomingCIP (GF := etcdDistGF) fresh gBoot ρ.lw
    let HkS := crHookAt (GF := etcdDistGF) (incomingTrip fresh ρ.lw) (1 : Qp).half.half
    let IrIn := fun _ : backend.BNames => (iprop(True) : IProp etcdDistGF)
    let QIn := fun (_ : backend.BNames) (_ : w64) => (iprop(True) : IProp etcdDistGF)
    let TMt := fun cl tag => incomingTM fresh cl tag ρ.lw IrIn QIn
    let TMht := fun cl tag => heldClaimRow (incomingMeta fresh cl tag ρ.lw) ρ.lw IrIn QIn
    let Chan := fun (α : ApplyNames) (lw : GName) => {srvApi.srvChan (GF := etcdDistGF) α lw with loan := true}
    let row := SnapshotRow.guarded p hSnap
    {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ciRaftTerm γ.ci rtm ∗
        isServerM s γ ci TM E ρ γr (Lk := links γr k0 ρ.lw) (PrW := prsW γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl)
          (HkS := HkS) (TMs := TMo) (TMh := TMoh) ∗ isServerApplyAll s γr ∗
        srvMemberIDAddr s ↦□ nid ∗
        taEntriesAddr ap ↦□ es ∗ es ↦*□ ([] : List Loc) ∗
        taSnapshotAddr ap ↦□ sn ∗ ownSnapM sn DFrac.discard sv ∗
        (letI := srvStor (GF := etcdDistGF) γr.raft.raft; iprop(snapshotCert γr.raft.raft.cl srvClusterN (snapTrip sv sv.Metadata'.ConfState'.lists) ∗
          nodeSnapLocal γr.raft.raft.cl nid sv.Metadata'.Index')) ∗
        taNotifycAddr ap ↦□ nc ∗
        isNotify2 γnc nc (rnSnapSent1 γn.wal γn.walK.γc sv.Metadata'.Index') iprop(True) ∗
        notifyRcvN γnc 0 ∗
        taRaftAdvancedCAddr ap ↦□ rac ∗
        rnAdvChan rac (letI := srvStor (GF := etcdDistGF) ρ.raft.raft
          iprop(nodeAppliedLb ρ.raft.raft.cl nk (uint.nat sv.Metadata'.Index') ∗
            nodeCommitLb ρ.raft.raft.cl nk (uint.nat sv.Metadata'.Index') ∗
            srvFrozenAt γs (uint.nat sv.Metadata'.Index') ∗
            srvFrozenBelow γs (uint.nat sv.Metadata'.Index') ∗
            rnWalHanded γn (uint.nat sv.Metadata'.Index'))) ∗
        taRaftTermAddr ap ↦□ rt ∗ taReplayField ap ∗ rnRtOk γn rt n ∗ srvMergeAttachment s γr γn ∗ monoNatAuthOwn γr.cursor 1 n ∗ (∃ p : Loc, epReplayConfAddr ep ↦ p) ∗
        epAppliedIAddr ep ↦ ai ∗ epAppliedTAddr ep ↦ at0 ∗ epConfState ep cs ∗
        srvSnapState s ep mst γs ai (W64 0) ∗ applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗
        ciApplying ci a t ∗ srvLgReader s ∗ srvGoRes s ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvBemuReaderAt s E.γbe E.γlv ∗
        srvApplyKVM s E ρ.wait γ ρ.lw x sa (row.be s E ρ.lw) (Chan γ ρ.lw) ∗ srvAppliedOwn γr g ∗ appliedLogAt γr g x.log ∗
        srvWTPool E γp ∗ srvWTTaken γp.cnt w ∗ kvAppliedM γr.raft γr.kv A x sa ∗ srvRestRpM E γr A r0 ∗
        srvApRes s γr k0 A ∗ (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E.γ ∗ ⌜kv = E.kv⌝) ∗
        rnWalTokA γn (srvRAddr s) q Mpin.Own Mpin.Cb Mpin.Hn ∗
        srvSnapOwnL (some Mpin) s ci E γr γ g TMo TMoh ∗
        ciRaiseKit (CIPc γr.raft.raft.cl γ.reg γ.dn) γn rtm ∗
        □ srvRtCert γr.raft.raft.cl sv.Metadata'.Index' (rtMax rtm rt) }}
      (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applyAll")) (Val #ep))
        (Val #ap))
    {{ RET #();
        ∃ (γ' : ApplyNames) (TM' : MetaCI → IProp etcdDistGF) (E' : apply.AEnv etcdDistGF) (b' : GoInterface)
          (st' : ApplyState) (A' : List EntryModel) (cs' : Loc),
          ⌜beSucc γ E γ' E'⌝ ∗
          ciRaftTerm γ'.ci (rtMax rtm rt) ∗ monoNatAuthOwn γr.cursor 1 n ∗ epReplayConfAddr ep ↦ (null : Loc) ∗ isServerM s γ' ci TM' E' ρ γr (Lk := links γr k0 ρ.lw) (PrW := prsW γr k0 γ'.ph.ls)
            (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMs := TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')))
            (TMh := TMht γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index'))) ∗ srvApRes s γr k0 A' ∗
          srvRLogLb γr.raft A' ∗
          epAppliedIAddr ep ↦ sv.Metadata'.Index' ∗ epAppliedTAddr ep ↦ sv.Metadata'.Term' ∗
          epConfState ep cs' ∗ epCsAt ρ.raft γn.k0 A' cs' ∗
          srvSnapState s ep mst γs sv.Metadata'.Index' (W64 0) ∗ applyThreadOpt γ' qo st' ∗
          applyBackend γ' ci b' ∗ ⌜srvBeTie E' b'⌝ ∗ ciApplying ci a t ∗
          srvLgReader s ∗ srvGoRes s ∗ mvcc.api.mvccReaders E'.γ 1 ∗ srvBemuReaderAt s E.γbe E.γlv ∗
          srvAppliedOwn γr sv.Metadata'.Index' ∗ appliedAtLeast γr sv.Metadata'.Index' ∗
          srvWTTaken γp.cnt w ∗
          (∃ x' : apply.ApplyKV, srvApplyKVM s E' ρ.wait γ' ρ.lw x' (kvAuth γr.kv A') (row.be s E' ρ.lw) (Chan γ' ρ.lw) ∗
            appliedLogAt γr sv.Metadata'.Index' x'.log ∗
            kvAppliedM γr.raft γr.kv A' x' (kvAuth γr.kv A') ∗ srvRestM E' γr k0 A') ∗
          (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E'.γ ∗ ⌜kv = E'.kv⌝) ∗ rnWalTokA γn (srvRAddr s) q Mpin.Own Mpin.Cb Mpin.Hn ∗
          srvSnapOwnL (some Mpin) s ci E' γr γ' sv.Metadata'.Index' (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')))
            (TMht γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index'))) ∗
          ⌜loopOkL γ' st' sv.Metadata'.Index' ∧ ciEff γ' st'.k = sv.Metadata'.Index' ∧
            A <+: A' ∧ (γr.raft.pre ++ A').length = uint.nat sv.Metadata'.Index' ∧
            lastTermIs A' sv.Metadata'.Term'⌝ }}

set_option maxHeartbeats 12000000 in
theorem etcdserver.EtcdServer.applyAll.wp_proofSnapPinnedSnapshot [HasExt reflectExt] (fresh : Bool) (key : Option GName) [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    (hSnapshot : snapPinnedLaw L fresh key) : applyAllPinnedLaw L fresh key := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cn dep bl i γdPin γf p γil gBoot owner δ hSnap Hr hIES hLg hInfo hLLC hLD hRTx hrRL hrRU hrUR
    hU64 hGI hGT hOSB hOn hSave hPut hBUR hID hName hSafe Hp hsh hWA hj hLR hSTP hCIg hNAB hNAuB hNMB
    hClose hCRec hRAP hAP hMID hMembers hNUA hGL hAt hDt hSRD hLk hGrant hCk hTTL hRv hLead hTerm hFS hAG hRec
    hTODO hAE hBk hV hSINC hMsgGT hCM hSMS hGTo hRSn hImg hx hOnPlain hSRT Mpin hLA hHn TMo TMoh
  intro s γ ci TM E ρ γr k0 b ep ap es sn sv rac nc st ai at0 a t cs x A mst γs γp γnc w nid nk q γn rt n
    sa ag r0 rtm reg hrPin hγPin hMem hremote hcI hrtP hany hag hgi hi61 hboot hAL hcia hpg hpeers hr0bk hraft hc0 hch hlog0 hγn hnI hbase hns
    links prsW qo CIPc HkS IrIn QIn TMt TMht Chan row
  have hCP : ∀ cl greg gdn k tm rt, CIPc cl greg gdn k tm rt ⊢ srvCIP cl greg gdn k tm rt := by
    exact incomingCIP_srvCIP fresh gBoot ρ.lw
  have hOb : ∀ cl tag, tmObsLaw (GF := etcdDistGF) cl (TMt cl tag) :=
    fun cl tag => incomingTM_obs fresh cl tag ρ.lw IrIn QIn
  have hFz : ∀ cl tag, tmFreezeLawH (GF := etcdDistGF) cl (TMt cl tag) (CIPc cl) (TMht cl tag) :=
    fun cl tag => incomingTM_freezeH fresh cl tag ρ.lw gBoot IrIn QIn (fun _ => metaTMR_Q_true)
  have hai : uint.Z ai < uint.Z sv.Metadata'.Index' := by omega
  obtain ⟨ic, hEq, htake, hic, hdfSlot⟩ := hLA s γr nid γn.commit0 hMem
  let S := memberPinStore cn dep bl i L γdPin γf owner δ ic p key
  obtain ⟨hTk, hRm, hCb, hloc, hImgEq, hIM⟩ := hEq
  have hmulti : ¬ ∃ id, γr.raft.raft.cl.leaderIds = GMap.listToSet [id] := by
    rintro ⟨id, he⟩
    exact hremote id he
  have hids : ¬ ∃ id, cn.γ.cl.leaderIds = GMap.listToSet [id] := by
    rw [hrPin] at hmulti
    exact hmulti
  have hpathEq : ∀ (s : Loc) (γbe γlv : GName) (B : backend.BNames) (dd : GoString) (J : Fs.Ino),
      Mpin.pathAt s γbe γlv B dd J =
        incomingPath (pinTemp L cn dep bl i) (pinPermit L cn dep bl i γdPin γf key) s γbe γlv dd J key B := by
    intros
    unfold SrvLent.pathAt
    rw [hdfSlot]
    cases key with
    | none => rfl
    | some k => simp only [Option.map, pinSlot, if_neg hids, incomingPath]
  have hoffEq : ∀ γbe, Mpin.offAt γbe = incomingOff (GF := etcdDistGF) γbe key := by
    intro γbe
    unfold SrvLent.offAt
    rw [hdfSlot]
    cases key <;> rfl
  simp only [srvSnapOwnL.eq_2, srvSnapResL.eq_2, srvEpochOpen_multi hmulti, hpathEq, hoffEq]
  cases hM : E.authMode with
  | any => exact absurd hM hany
  | offN γo =>
    wp_start as ⟨-, #Hsrv, -⟩
    iapply (isServerM_off s γ ci TM E ρ γr _ (by simp [hM, auth.AuthMode.isOn]) (links γr k0 ρ.lw) (prsW γr k0 γ.ph.ls)
      (CIPc γr.raft.raft.cl) HkS TMo TMoh) $$ Hsrv
  | on γa =>
  have hon : E.authOn = true := by simp [apply.AEnv.authOn, hM, auth.AuthMode.isOn]
  rw [hon] at hch
  try simp only [srvApplyKVM_true, kvAppliedM_true]
  wp_start as ⟨Hrtm, #Hsrv, #Hsa, #Hnid, #Hes, #Hesl, #Hsnf, Hsnv, ⟨#Hcert, #Hsloc⟩, #Hncf, #Hnc2, Hnr0,
    #Hracf, #Hracc, #Hrtf, #HreplayField, #Hrt, #Hmerge, Hcursor, HbootField, Hai, Hat, Hcs, Hss, Hst, Hbe, Happ, Hlr, Hgr, Hrdk, Hbr, HKV, Hao, #Hlog,
    #HW, HWA, Hka, HRS, HAR, #Hkv, HwalT, Hso, #Hraise, #HRtC⟩
  icases srvApRes_cfg_size s γr _ $$ HAR with ⟨HAR, %hsz20⟩
  ihave #Hsrv' := Hsrv
  iunfold isServerM at Hsrv'
  icases Hsrv' with ⟨%Hρrd, -, -, ⟨%fv, #Hfl⟩, #Hatm, -, #HrnS, -⟩
  iunfold srvFieldsAtM at Hfl
  icases Hfl with ⟨#Hlgf, #Hlgnn, -, -, -, %Henv0, -, -, -, -, -, -, -, -, -, #Hmid, -⟩
  ihave Hinit : (srvInit : IProp etcdDistGF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, -, ⟨%g, #Hg, #Hgs⟩, ⟨%bsl, #Hbsl⟩, -⟩
  ihave #Pbe : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hatm' := Hatm
  iunfold srvAtomicsM at Hatm'
  icases Hatm' with ⟨#Hainv, -, #HkiM⟩
  ihave #Hkvi := srvKVInvsM_true s E γr $$ HkiM
  ihave #Hkvi2 := Hkvi
  iunfold srvKVInvs at Hkvi2
  icases Hkvi2 with ⟨#HkI0, -, #Hrli, -, -, %Hkvp, -, -, -⟩
  obtain ⟨⟨hw1, hw2, hw3, hw4⟩, -⟩ := Hkvp
  icases kvAppliedOn_sa γr A x sa $$ Hka with ⟨Hka, %hsa⟩
  subst hsa
  icases Hso with ⟨#Hro0, %HleaseRow, Hsres⟩
  ihave #Hro : srvSnapROL S.Rm s ci E γr $$ []
  · rw [← hRm]; iexact Hro0
  ihave #Hro' := Hro
  iunfold srvSnapROL at Hro'
  icases Hro' with ⟨%cfg, %ss, %hk, %lgh, %stp, %γd, %idm, %al, %ast, %lp, %cl, %ps, %dir, %d,
    %Hp, #Hcflg, #Hcfzl, #Hcfdd, #Hcffg, #Hfg, #Hvoff, #Hcfq, #Hcfw, #Hssf, #Hssi, #Hhkf, #Hhk, #Hstp, #Hidm,
    #Hdinv, #Half, #Hauf, #Hlpf, #Hclf, #Hal, #HalOk, #HauOk, #HauR, #HauSK, #HlpOk, #HlpCfg, #HlpMt, #Hrc,
    #HclOk, #Hvc, #Hks, #HlpI, #HlpM, ⟨#Hkvaddr, #Hkvm⟩, #Hcfg, #Hclgz, -, #Hsws⟩
  obtain ⟨hkb, hdbo, hmm, hsl, hdirps, hsop, hbr, hci, hhk, hwf, hlim, hlp,
    halbi, hmbP, hRO, hrb, hdd, hnf⟩ := Hp
  icases HlpM with ⟨%Hmo, #HlpM, #HgrantGuard⟩
  icombine Hnid Hidm gives %Hidn
  subst Hidn
  -- (2026-12-28) the member's snapshot directory, by raft's names (`rnSnapInv`)
  have hslw : γn.node.snapLoc nid = some γd := by rw [hγn]; exact hsl
  ihave %hnidw : ⌜nid = γn.id⌝ $$ []
  · iunfold srvMergeAttachment at Hmerge
    icases Hmerge with ⟨#Hmidn, -⟩
    icombine Hnid Hmidn gives %h
    ipureintro; exact h
  rw [hnidw] at hslw
  ihave #Hcok := Hrli
  iunfold srvRaftLogInv at Hcok
  icases Hcok with ⟨-, #Hcok, -⟩
  iunfold srvClusterOk at Hcok
  icases Hcok with ⟨-, -, -, -, -, -, -, %Hsloc'⟩
  ihave #Hsaved : snapSaved γd sv.Metadata'.Index' $$ []
  · iunfold snapSaved
    letI := srvStor (GF := etcdDistGF) γr.raft.raft
    iapply (nodeSnapLocal_elem γr.raft.raft.cl nid γd (by rw [Hsloc'.1]; exact hsl))
    iexact Hsloc
  icases Hsres with ⟨%i0, %J, %d0, %al0, %dd, %Hkb0, Hstopc, Hbo, #Hal0, #Hdd, Hpath, #HdfOff, #Hbf0, HTk0⟩
  obtain rfl := srvBkTie_inj d d0 (hkb.symm.trans Hkb0)
  icombine Half Hal0 gives %Hale
  subst Hale
  icombine Hcfdd Hdd gives %Hdde
  subst Hdde
  ihave Hbo : backend.bOpen d.γB (srvOpenQ E.authMode) $$ [Hbo]
  · rw [hM]; iexact Hbo
  ihave HTk : iprop(S.Tk d.γB i0 J ag ∗ srvCfgFieldAddr s go!"DataDir" ↦□ S.dd) $$ [HTk0]
  · rw [← hTk]; iexact HTk0
  icases HTk with ⟨HSTk, #HdS⟩
  icombine Hcfdd HdS gives %HddS
  have HddS' : S.dd = cfg.DataDir' := by first | exact HddS.symm | exact HddS
  have hγd : γd = S.γsd := Option.some.inj (hsl.symm.trans hloc)
  subst hγd
  have hag' : uint.nat ag < uint.nat sv.Metadata'.Index' := by word
  have hc0' : γn.commit0 < uint.nat sv.Metadata'.Index' := by omega
  ihave #Hsdinv : rnSnapInv γn.node γn.id (config.snapDirOf cfg.DataDir') S.γsd S.img S.Rm $$ []
  · iunfold rnSnapInv
    isplitr
    · ipureintro; exact hslw
    rw [show S.img = srvImageM γr.raft.raft from funext fun j => funext fun Dj => hImgEq j Dj]; iexact Hdinv
  wp_auto_lc 2
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  have ht := htake E.γbe E.γlv d.γB i0 J ag sv.Metadata'.Index' hag' hc0'
  rw [HddS'] at ht
  imod ht $$ Hlc1 Hlc2 HSTk Hsaved Hpath Hnc
    with ⟨Hnc, Hpath, %D, %js, %isrc, HLT, #HimgD, HSheld⟩
  imodintro
  iframe Hnc
  ihave #Himg : srvImageOn γr.raft.raft sv.Metadata'.Index' D $$ []
  · rw [← srvImageM_on, ← hImgEq]; iexact HimgD
  have hai0 : uint.Z ag = uint.Z γr.raft.ai0 + A.length := by
    rw [hraft]; have := hAL; word
  imod snapRecv_imageOnR γr.raft.raft γr E sv.Metadata'.Index' ag D d A x cl _ _ hkb hraft hc0 hch
      hlog0 hai0 hgi hboot hRO r0 k0 hpeers $$ Hkvi Himg Hka HRS Hrc
    with ⟨Hka, HRS, %A', %u, #HA', %hcatch, %_hrestImg, %Hif, %Hpeer, %Hvot, #Him0, #HCp0⟩
  iunfold kvAppliedOn at Hka
  icases Hka with ⟨HkaL0, %Hch0⟩
  iunfold kvAppliedLOn at HkaL0
  icases HkaL0 with ⟨#HA0, Hhi0, #Hc0, %He0⟩
  ihave Hka : kvAppliedOn γr.raft γr.kv A x (kvAuth γr.kv A)
      (kvLeases γr.kv A) $$ [Hhi0]
  · iunfold kvAppliedOn; iunfold kvAppliedLOn; iframe HA0 Hhi0 Hc0
    ipureintro; exact ⟨He0, Hch0⟩
  have HxA : x.log = kvModel γr.kv A ∧ x.crev = crevOf γr.kv A := by
    refine ⟨?_, Hch0.2⟩
    unfold kvModel; rw [← He0]
  imod snapRecv_kv_jumpOn E γr A A' x _ Hif.pre (by have := Hif.hst.2; omega) $$ Hkvi Hka HA'
    with ⟨%Hnso, HkaL⟩
  obtain ⟨tI, hmeta⟩ := Hif.hmetaI
  ihave #HcpI : srvCIPair γr.raft.raft.cl sv.Metadata'.Index' tI $$ []
  · ihave #HimgU := Himg
    first | iunfold srvImage at HimgU | iunfold srvImageOn at HimgU
    icases HimgU with ⟨-, (%h0 | #Hp)⟩
    · exfalso; rw [h0] at hai; word
    · have hmt : metaTermOf D = tI := metaTermOf_of_metaIs hmeta
      rw [← hmt]; iexact Hp
  ihave #HauS : snapAuthResM E.authMode s ast E.RD γr A' $$ []
  · iapply snapAuthResM_on s ast E γr A' γa hM; iframe Hauf HauSK
  iunfold srvApRes at HAR
  icases HAR with ⟨%bh, %ix, %lgh', %tl, %lid, %cl', %lgc, %cid, %prs, #Hbhf, #Hbh, #Htrf, #Hmidf,
    #Hclf', #Hlgcf, #Hlgcnn, #Hcidf, Hmr, %Hpc, #Hdl⟩
  icombine Hclf Hclf' gives %Hcle
  subst Hcle
  icombine Hidm Hmidf gives %Hlide
  subst Hlide
  iunfold ccMembRes at Hmr
  icases Hmr with ⟨#Hrc', %γN, %c, %ps0, %Hcl, ⟨Htlive, Hback⟩, -, %Hdk0⟩
  imod restModelAt_bootUrls_inv γr k0 A (by rw [hc0, hraft]; simp) $$ Hrli HA0 with %HbU
  obtain ⟨-, HbC, HbSz⟩ := HbU
  obtain ⟨ps', hmdI, hiffI, hdkI⟩ := ccDirOk_image Hdk0 HbC
    (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem Hpeer (restModel_memIdOk' _ _ _)
  have hurlI : membership.memUrlsOk (membership.memUrls (memBoot γr.raft.raft.boot))
      (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem := by
    intro k mm hk
    have e := Hpeer k
    rw [hk] at e
    exact e.symm
  have hmszI : GMap.size (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem ≤ 2 ^ 62 :=
    HbSz _ (fun k h => by
      have e := congrArg Option.isSome (Hpeer k)
      simp only [Option.isSome_map] at e
      rw [← e]; exact h)
  ihave #HmdI : iprop(⌜membersDirOk (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem ps'
      γN.dir⌝ : IProp etcdDistGF) $$ []
  · ipureintro; exact hmdI
  iunfold srvSnapState at Hss
  icases Hss with ⟨%sd0, %sm0, %sf0, Hsd0, Hsm0, Hsf0, %Hdm0, #Hmst, #Hslb0⟩
  ihave #Hsa' := Hsa
  iunfold isServerApplyAll at Hsa'
  icases Hsa' with ⟨%wt, %msc, %sc, #Hwtf, #Hwt, #Hmscf, ⟨%γm, %Hγm, #Hmidm, -, #Hrnf, #Hrnsi⟩, #Hscf,
    ⟨%stg, #Hstgf, #Hstgc⟩, ⟨%scu, #Hscuf, -⟩, #Hinf, -,
    ⟨%tr, %γNt, %lidt, %SN, %TSN, #Htrf2, #Htr, %HγNt⟩, -, %Hkv0⟩
  ihave #Hcfg' := Hcfg $$ %sc %scu Hscf Hscuf
  iunfold srvGoRes at Hgr
  icases Hgr with ⟨HgrW, HthT⟩
  have hposS : 0 < uint.Z sv.Metadata'.Index' := by have := hai; word
  imod snap_csIdCount γr.raft sv hposS hi61 hsz20 hboot $$ Hrli Hcert with %hcsz
  have hS := hSnapshot cn dep bl i γdPin γf p γil gBoot owner δ ic k0 hSnap Hr hIES hLg hInfo hLLC hLD hRTx hrRL hrRU hrUR
    hU64 hGI hGT hOSB hOn hSave hPut hBUR hID hName hSafe Hp hsh hWA hj hLR hSTP hCIg hNAB hNAuB hNMB
    hClose hCRec hRAP hAP hMID hMembers hNUA hGL hAt hDt hSRD hLk hGrant hCk hTTL hRv hLead hTerm hFS hAG hRec
    hTODO hrb TMo TMoh Mpin.Own Mpin.Cb Mpin.Hn s ep ap sn sv γ ci TM E ρ γr ai at0 sd0 nc
      { cfg with SnapshotCount' := sc, SnapshotCatchUpEntries' := scu } ss hk hai hcsz d D lgh hkb
      hdbo hsop ⟨hwf, hlim, hci, hhk⟩ hmm hdd tI hmeta st b (by omega) (by omega)
      al ast lp cl x A r0 hRO A' u HxA Hif.hst Hif.nolease
      hbr hlp γp stp
      i0 J HddS' hCb hHn hnf ⟨Hif.halarm, Hnso⟩
      halbi hmbP Hif.hmemb _ Hif.himg hurlI hmszI Hvot (snapImage_clusterVerIn Hif hcatch hr0bk) γN tl c prs γN.dir ps' _ rfl Hdk0.net hiffI Hcl.1 sm0 cs
      cfg.ServerFeatureGate' cfg.QuotaBackendBytes' cfg.WarningApplyDuration'
      Hif.pre (by
        have h0 : γr.raft.ai0 = W64 0 := by rw [hraft]
        have := Hif.len; rw [h0, show uint.Z (W64 0) = 0 from rfl]; omega)
      ⟨by rw [Hif.hclaim.1, srvClaimM_pre_nil _ _ (by rw [hraft])], Hif.hclaim.2⟩
      (by first | exact Hif.hA' | (rw [hon]; exact Hif.hA')) hcatch (by first | exact Hif.hlease | (rw [hon]; exact Hif.hlease)) (by rw [hraft]) (by rw [hraft]) Hmo hany
      (by rw [hM]; exact ⟨⟨halbi.2.1, halbi.2.2.1, halbi.2.2.2⟩, Hif.hauthI,
        by have := Hif.len; omega⟩)
      γnc γn q hns (rtMax rtm rt) hrtP hc0 hch hlog0
      reg hrPin hγPin
  ihave #HsrvG := Hsrv
  iunfold isServerM at HsrvG
  icases HsrvG with ⟨-, #HsciG, -, -⟩
  iunfold isServerCI at HsciG
  icases HsciG with ⟨#HcifG, #HisCIG, -, -⟩
  ihave #HrpkgG : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  ihave #HcipkgG : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  wp_apply hIES sn DFrac.discard (some sv) $$ [Hsnv] as %bE ⟨%HbE, Hsnv⟩
  · simp only [snapOpt]; iexact Hsnv
  simp only [Option.elim] at HbE
  subst HbE
  ihave Hsnv : ownSnapM sn DFrac.discard sv $$ [Hsnv]
  · first | iexact Hsnv | (iunfold snapOpt at Hsnv; iexact Hsnv)
  have hneS : sv.Metadata'.Index' ≠ W64 0 := by intro h; rw [h] at hai; word
  simp only [hneS, decide_false]
  (try wp_auto)
  wp_apply (wp_ci_setRaftTermP hSRT γ ci (CIPc γr.raft.raft.cl γ.reg γ.dn) γn rtm rt n) $$ [Hrtm] as Hrtm
  · iframe Hrtm; iframe #
  (try wp_auto)
  try rw [hon] at hS
  simp only [srvApplyKVM_true] at hS
  ihave #Hcidc : ∃ cid : w64, membership.clusterCid (GF := etcdDistGF) cl cid $$ []
  · iexists cid; iunfold membership.clusterCid; iexact Hcidf
  have hmtE : E.mt = ρ.kv.lt.mt := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := Henv0; exact srvLpFix.mt h
  clear htake ht
  ihave #HlpMt' : lease.lF go!"minLeaseTTL" lp ↦□ ρ.kv.lt.mt $$ []
  · rw [← hmtE]; iexact HlpMt
  wp_apply hS
    $$ [Hrtm Hsnv Hnr0 Hai Hat Hsd0 Hlr Hbr HLT HSheld Hpath Hst Hbe HKV HRS Htlive Hsm0 Hcs HbootField Hstopc
      Hbo HthT HwalT]
    as ⟨Hrtm, Hsapp, Hnr1, HthT, HbootField, HwalT⟩
  · iframe #; iframe
    try itrivial
  (try wp_auto)
  ihave Hgr : srvGoRes s $$ [HgrW HthT]
  · iunfold srvGoRes; iframe HgrW HthT
  iunfold srvSnapAppliedCrash at Hsapp
  icases Hsapp with ⟨%γ', %TM', %E', %b', %st', %d', %x', %cs', %Lp, %is, %J', %Hsa1, #Hsrv1, Hai, Hat, Hsd,
    Hsm, Hcs, #Hcso, Hst, Hbe, Hlr, Hbr, HKV, HRS, Hstopc, Hbo, Hpath, #Hbf', HLtk, Htlive,
    ⟨%kv', #Hkvf', #Hkvi', %Hkve⟩⟩
  obtain ⟨hbs, hkb', hP', hRO', hlo', hci', hxl, hxcr, hxch, hL, hbb'⟩ := Hsa1
  ihave Hrdk : mvcc.api.mvccReaders (GF := etcdDistGF) E'.γ 1 $$ [Hrdk]
  · iapply (show mvcc.api.mvccReaders (GF := etcdDistGF) E.γ 1 ⊢ mvcc.api.mvccReaders E'.γ 1 by
      obtain ⟨-, _, _, _, _, _, _, _, _, _, _, hE⟩ := hbs; rw [hE]; exact .rfl)
    iexact Hrdk
  have hM' : E'.authMode = auth.AuthMode.on γa := by
    obtain ⟨-, _, _, _, _, _, _, _, _, _, _, hE⟩ := hbs; rw [hE]; exact hM
  ihave HKV : srvApplyKVOn s E' ρ.wait γ' ρ.lw x' (kvAuth γr.kv A') (row.be s E' ρ.lw) (Chan γ' ρ.lw) $$ [HKV]
  · iExactEq HKV; rfl
  wp_apply hAE s ep ap es $$ []
  · iframe #
  (try wp_auto)
  wp_apply hBk s E.γbe E.γlv none $$ [Hbr] as %be ⟨Hbr, -, %dB, -, #HbRO⟩
  · iframe #; iframe Hbr
  ihave #Hvoff := srvBeRO_etcdVerifyOff dB $$ HbRO
  wp_apply hLg s fv.lg $$ [Hlr] as ⟨-, Hlr⟩
  · iframe #; iframe Hlr
  (try wp_auto)
  wp_apply hV be fv.lg true bsl $$ []
  · iframe #
  (try wp_auto)
  iunfold gaugeSetSpec at Hgs
  wp_apply Hgs
  (try wp_auto)
  ihave #Hsrv1' := Hsrv1
  iunfold isServerM at Hsrv1'
  icases Hsrv1' with ⟨-, -, -, -, #Hatm1, -, -, -, -, #HnewSite⟩
  iunfold srvAtomicsM at Hatm1
  icases Hatm1 with ⟨#Hainv1, -, #HkiM1⟩
  ihave #Hkvi1 := srvKVInvsM_true s E' γr $$ HkiM1
  imod srvApplyKVOn_writer Hp Hr s E' γr ρ.wait x' _ (row.be s E' ρ.lw) (Chan γ' ρ.lw) $$ Hkvi1 HKV
    with ⟨HKV, #Hic, -, -, -⟩
  have hiL : uint.Z sv.Metadata'.Index' = uint.Z γr.raft.ai0 + A'.length := by
    rw [hraft]; have := Hif.len; word
  have hxm : x'.log = kvModel γr.kv A' := by rw [hxl] <;> rfl
  ihave #HkL : kvLogAtM γr sv.Metadata'.Index' x'.log $$ []
  · iunfold kvLogAtM; iexists A'; iframe HA'; ipureintro; exact ⟨hiL, hxm⟩
  ihave Hka : kvAppliedOn γr.raft γr.kv A' x' (kvAuth γr.kv A')
      (kvLeases γr.kv A')
    $$ [HkaL]
  · iunfold kvAppliedOn
    isplitl
    · rw [hxm]; iexact HkaL
    ipureintro; exact ⟨by first | exact hxch.trans (kvChainAt_alarmChain γr.kv A' hch).symm | (rw [hxch, hon, kvChainAt_alarmChain γr.kv A' hch]; done) | rw [hxch, kvChainAt_alarmChain γr.kv A' hch], hxcr⟩
  imod srvApplyKVOn_appliedPub Hp s E' ρ.wait x' _ γa hM' γr A' sv.Metadata'.Index' hiL (row.be s E' ρ.lw) (Chan γ' ρ.lw) $$ Hkvi1 HKV Hka
    with ⟨HKV, Hka, #Hpub⟩
  icases srvRestM_floor E' γr A' sv.Metadata'.Index' hiL $$ [HRS HA'] with ⟨Hcq, #Hnf, HRSw⟩
  · iframe HRS HA'
  imod applied_jumpM s E' γr ag sv.Metadata'.Index' x.log x'.log hgi
      (by rw [hxm, HxA.1]; exact kvModelOn_prefix γr.kv Hif.pre) _
    $$ Hainv1 Hao Hlog HkL Hic Hpub Hcq Hnf with ⟨Hao, #Hlb, #Hlog1, Hcq⟩
  ihave HRS := HRSw $$ Hcq
  iunfold isWaitTime at Hwt
  icases Hwt with ⟨%wi, %Hwi, -, #HTrig⟩
  subst Hwi
  wp_apply HTrig $$ []
  · iintro !>; iexact Hlb
  (try wp_auto)
  wp_apply wp_notify2_receive2 γnc nc _ _ $$ [Hnr1] as ⟨Hnr2, -⟩
  · iframe Hnc2 Hnr1
  (try wp_auto)
  have hpos : 0 < uint.Z sv.Metadata'.Index' := by have := hai; word
  have hρr : ρ.raft = γr.raft := by rw [← Hρrd]
  ihave #Hdl' := Hdl
  iunfold srvDynLog at Hdl'
  icases Hdl' with %Hlid
  imod epCsVoters_of_snap γr.raft sv cs' nid hpos hi61 Hlid hboot $$ Hrli Hcert Hcso with #Hcv
  ihave %hltA := lastTermIs_of_snap γr.raft sv A' hpos hi61 (by rw [hraft]) Hif.len $$ Hrli Hcert HA'
  have hlenP : (γr.raft.pre ++ A').length = uint.nat sv.Metadata'.Index' := by
    rw [hraft]; simp only [List.nil_append]
    have := Hif.len; have := uint_nat_eq sv.Metadata'.Index'; omega
  ihave Hecs0 := epCsAt_of_voters_inv ρ.raft γn.k0 A' cs' ⊤ (by simp) (by
      rw [hρr, hlenP]; have := hboot; have := uint_nat_eq sv.Metadata'.Index'; omega) $$ [Hrli HA' Hcv]
  · rw [hρr]; iframe Hrli HA' Hcv
  imod Hecs0 with #Hecs
  have hmo : srvMemOk γr.raft γr.kv.c0 k0 A' := by
    have hks : ∀ k, ((restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A')).mem !! k).isSome =
        ((memBoot γr.raft.raft.boot) !! k).isSome := fun k => by
      rw [hcatch]
      have := congrArg Option.isSome (Hpeer k)
      simpa only [Option.isSome_map] using this
    refine ⟨fun k hk => HbC k (by rw [← hks]; exact hk), Hpc.2.2.1, fun _ k hk => ?_⟩
    rw [hks]; exact Hdk0.boot k (Hdk0.cfg k hk)
  have hcov : srvPeersCover γr.raft γr.kv.c0 nid k0 A' Lp := srvPeersCover_of_cfg _ _ _ _ _ _ hmo fun f hf hne =>
    hL f ((netRh_member γN f).2 (Hdk0.cfg f hf)) hne
  ihave HAR' : srvApRes s γr k0 A' $$ [Htlive Hback]
  · iunfold srvApRes
    iexists bh, ix, lgh', tl, nid, cl, lgc, cid, Lp
    iframe Hbhf Hbh Htrf Hmidf Hclf' Hlgcf Hcidf Hdl
    isplitr
    · iexact Hlgcnn
    isplitl [Htlive Hback]
    · iunfold ccMembRes
      iframe Hrc'
      iexists γN, c, ps'
      iframe Htlive Hback
      ipureintro; rw [hcatch]; exact ⟨Hcl, hmdI, hdkI k0 A'⟩
    ipureintro; exact ⟨hcov, hmo⟩
  ihave #HnewReg := srvLeaseSite_revokeReg s E' d' hkb' $$ HnewSite
  ihave #Hro1 := srvSnapROL_succ Mpin.Rm s ci γr d d' al ast lp cl hbs hkb hkb' hP'
    hRO' $$ [HnewReg Hro0 Half Hauf Hlpf Hclf]
  · iframe HnewReg Hro0 Half Hauf Hlpf Hclf
  ihave #HdfOff' : incomingOff (GF := etcdDistGF) E'.γbe key $$ []
  · rw [beSucc_γbe hbs]; iexact HdfOff
  ihave Hpath : incomingPath (pinTemp L cn dep bl i) (pinPermit L cn dep bl i γdPin γf key)
      s E'.γbe E'.γlv cfg.DataDir' J' key d'.γB $$ [Hpath]
  · rw [beSucc_γbe hbs, beSucc_γlv hbs]; iexact Hpath
  ihave Hso' : srvSnapROL Mpin.Rm s ci E' γr ∗ ⌜γr.kv.lm = .revocable → Mpin.rowOk E'.lpRow γr⌝ ∗
      (∃ (ino J : Fs.Ino) (d : mvcc.KBReal) (al : Loc) (dd : GoString),
      ⌜E'.BkTie = srvBkTie d⌝ ∗
      srvStopChansM (some ino) γr.raft.raft.cl γ' d (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')))
        (TMht γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index'))) ∗
      backend.bOpen d.γB (srvOpenQ E'.authMode) ∗
      srvAlarmStoreAddr s ↦□ al ∗
      srvCfgFieldAddr s go!"DataDir" ↦□ dd ∗
      incomingPath (pinTemp L cn dep bl i) (pinPermit L cn dep bl i γdPin γf key) s E'.γbe E'.γlv dd J key d.γB ∗
      incomingOff E'.γbe key ∗ backend.bFile d.γB (config.backendPathOf dd) ∗ Mpin.Tk d.γB ino J sv.Metadata'.Index') $$ [Hstopc Hbo Hpath HLtk]
  · iframe Hro1
    isplitr
    · ipureintro
      obtain ⟨-, _, _, _, _, _, _, _, _, _, _, hE⟩ := hbs
      rw [hE]; exact HleaseRow
    iexists is, J', d', al, cfg.DataDir'
    iframe Hstopc Hbo Half Hcfdd Hpath HdfOff' Hbf'
    isplitr
    · ipureintro; exact hkb'
    rw [hTk, HddS']
    iframe Hcfdd HLtk
  iunfold epConfState at Hcs
  icases Hcs with ⟨Hcs, #Hcsok⟩
  ihave Hfin : iprop(∀ stF : ApplyState, ⌜loopOkL γ' stF sv.Metadata'.Index' ∧
        ciEff γ' stF.k = sv.Metadata'.Index'⌝ -∗
      epAppliedIAddr ep ↦ sv.Metadata'.Index' -∗ epAppliedTAddr ep ↦ sv.Metadata'.Term' -∗
      epConfStateAddr ep ↦ cs' -∗ srvSnapState s ep mst γs sv.Metadata'.Index' (W64 0) -∗
      applyThreadOpt γ' qo stF -∗ applyBackend γ' ci b' -∗ ciApplying ci a t -∗ srvLgReader s -∗
      srvGoRes s -∗ mvcc.api.mvccReaders E'.γ 1 -∗
      srvApplyKVOn s E' ρ.wait γ' ρ.lw x' (kvAuth γr.kv A') (row.be s E' ρ.lw) (Chan γ' ρ.lw) -∗
      kvAppliedOn γr.raft γr.kv A' x' (kvAuth γr.kv A')
      (kvLeases γr.kv A') -∗
      srvRestM E' γr k0 A' -∗ monoNatAuthOwn γr.cursor 1 n -∗ epReplayConfAddr ep ↦ (null : Loc) -∗ srvAppliedOwn γr sv.Metadata'.Index' -∗ Φ #()) $$ [HΦ Hbr HAR' HWA HwalT Hso' Hrtm]
  · iintro %stF %HF Hai Hat Hcs Hss Hst Hbe Happ Hlr Hgr Hrdk HKV Hka HRS Hcursor HbootField Hao
    ihave Hcs : epConfState ep cs' $$ [Hcs]
    · iunfold epConfState; iframe Hcs Hcsok
    ihave Hrtm : ciRaftTerm γ'.ci (rtMax rtm rt) $$ [Hrtm]
    · rw [hbs.1]; iexact Hrtm
    iapply HΦ
    iexists γ', TM', E', b', stF, A', cs'
    iframe Hrtm Hcursor HbootField
    isplitr
    · ipureintro; exact hbs
    iframe Hsrv1 HAR' HA' Hai Hat Hcs Hecs Hss Hst Hbe Happ Hlr Hgr Hrdk Hbr Hao Hlb HWA HwalT Hso'
    isplitr
    · ipureintro; rw [hbb']; exact srvBeTie_mk d' hkb'
    isplitl [HKV Hka HRS]
    · iexists x'; iframe HKV Hlog1 Hka HRS
    isplitr
    · iexists kv'; iframe Hkvf' Hkvi'; ipureintro; exact Hkve
    ipureintro; exact ⟨HF.1, HF.2, Hif.pre, hlenP, hltA⟩
  iunfold rnAdvChan at Hracc
  icases Hracc with ⟨%γac, #Hracc⟩
  ihave #HstgS := Hstgc
  iunfold stopChan at Hstgc
  icases Hstgc with ⟨%γsg, #Hstgc⟩
  wp_apply_core chan.wp_select_blocking_nil
  iapply BigAndL.bigAndL_cons.2
  isplit
  rotate_left
  · iapply BigAndL.bigAndL_cons.2
    isplit
    · ileft
      simp only [chan.blockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, stg, γsg
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply ownStopChan_is_chan $$ Hstgc
      iapply stop_chan_receive _ _ _ _ _ $$ Hstgc
      iintro ⟨-, -⟩
      (try wp_auto)
      ihave Hss : srvSnapState s ep mst γs sv.Metadata'.Index' (W64 0) $$ [Hsd Hsm Hsf0]
      · iunfold srvSnapState; iexists _, _, _; iframe Hsd Hsm Hsf0 Hmst Hslb0
        ipureintro; constructor <;> word
      have hF : loopOkL γ' st' sv.Metadata'.Index' ∧ ciEff γ' st'.k = sv.Metadata'.Index' :=
        ⟨hlo', hci'⟩
      iapply Hfin $$ %st' %hF Hai Hat Hcs Hss Hst Hbe Happ Hlr Hgr Hrdk HKV Hka HRS Hcursor HbootField Hao
    iapply BigAndL.bigAndL_nil.2
    itrivial
  ileft
  simp only [chan.blockingClausePre]
  iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, rac, γac
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply ownStopChan_is_chan $$ Hracc
  iapply stop_chan_receive _ _ _ _ _ $$ Hracc
  iintro ⟨-, -⟩
  (try wp_auto)
  ihave Hfs : srvFS s $$ [Hsf0]
  · iunfold srvFS; iexists _; iexact Hsf0
  wp_apply hSINC s γr ep sv.Metadata'.Index' (by word) $$ [Hfs Hai Hsd Hsm]
    as ⟨Hfs, Hai, Hsd, Hsm⟩
  · iframe #; iframe
  (try wp_auto)
  iunfold srvFS at Hfs
  icases Hfs with ⟨%sf1, Hsf1⟩
  ihave Hss : srvSnapState s ep mst γs sv.Metadata'.Index' (W64 0) $$ [Hsd Hsm Hsf1]
  · iunfold srvSnapState; iexists _, _, _; iframe Hsd Hsm Hsf1 Hmst Hslb0
    ipureintro; constructor <;> word
  have hF : loopOkL γ' st' sv.Metadata'.Index' ∧ ciEff γ' st'.k = sv.Metadata'.Index' := ⟨hlo', hci'⟩
  have hlenZ : uint.Z sv.Metadata'.Index' = (A'.length : Int) := Hif.len
  iunfold srvMergeAttachment at Hmerge
  icases Hmerge with ⟨-, %srcChan, %pin, #Hcf, #Hmscb, #Hlocpin, #Htagpin⟩
  icombine Hmscf Hcf gives %hchan
  subst srcChan
  iunfold isRNMsgSnapC at Hmscb
  icases Hmscb with ⟨%γc, #Hmscb⟩
  ihave #Hmscch := is_bag_is_chan γc msc _ $$ Hmscb
  ihave #Ppb : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  wp_apply_core chan.wp_select_nonblocking
  isplit
  · iapply BigAndL.bigAndL_cons.2
    isplit
    · simp only [chan.nonblockingClausePre]
      iexists Loc, inferInstance, inferInstance, inferInstance, inferInstance, msc, γc
      isplitr
      · ipureintro; rfl
      isplitr
      · iexact Hmscch
      unfold nonblockingRecvAu
      isplit
      · iapply chanBag_nbRecv γc msc _ _ $$ Hmscb
        iintro %m HP
        iunfold rnSnapMsg at HP
        icases HP with ⟨%sm, Hm, %Hty, #Hsm, -, #Huf, #Hsrc⟩
        ihave %Hsh := (letI := srvStor (GF := etcdDistGF) γn.node; sentMsg_shape γn.node.cl srvClusterN γn.id sm) $$ Hsm
        obtain ⟨sn, hsn, -⟩ := Hsh.2 Hty
        ihave Hidx := srv_merge_index γn γr pin ⟨m, sm⟩ sn rt n Hty hsn hbase
          $$ Hsrc Hrt Hsm Hlocpin Htagpin
        rw [hγn]
        letI := srvStor (GF := etcdDistGF) γr.raft.raft
        ihave %Hsnp := srv_sentSnap_pos γr γn.id sm sn Hty hsn $$ [Hrli Hsm]
        · iframe Hrli Hsm
        repeat (
          fail_if_success wp_bind (App (Val (GoInstruction _)) (Val _))
          wp_pure)
        wp_bind (App (Val (GoInstruction _)) (Val _))
        iapply wp_go_step_receipt'
        case hv => first | rfl | simp [val.isPanic]
        inext
        iintro Hr1 Hl1
        iapply wp_value'
        repeat (
          fail_if_success wp_bind (App (Val (GoInstruction (MethodResolve _ _))) (Val _))
          first | wp_pure | wp_load | wp_store | wp_alloc_auto)
        wp_bind (App (Val (GoInstruction (MethodResolve _ _))) (Val _))
        iapply wp_go_step_receipt'
        case hv => first | rfl | simp [val.isPanic]
        inext
        iintro Hr2 Hl2
        iapply wp_value'
        (try wp_auto)
        wp_apply (hMsgGT.1 m (DFrac.own 1) DFrac.discard false sm) $$ [Hm] as Hm
        · iframe #; iframe Hm
        (try wp_auto)
        wp_if_destruct
        · -- The message belongs to the term of this apply batch.
          ihave ⟨Hcursor, %hidxRaft⟩ := Hidx $$ %(by exact True.intro) Hcursor
          (try wp_auto)
          ihave #HW' : srvWTPool E' γp $$ []
          · obtain ⟨-, p, P, f, cc, RO, RW, γl, γk, γo, PB, hE⟩ := hbs
            rw [hE]
            iunfold srvWTPool at HW
            unfold srvWTPool
            rw [show (E.onBe p P f cc RO RW γl γk γo PB).γbe = E.γbe from rfl]
            iexact HW
          icases srvApplyKVOn_coreA s E' ρ.wait x' _ (row.be s E' ρ.lw) (Chan γ' ρ.lw) $$ HKV with ⟨%ua, HKVc, HAr, HKVk⟩
          ihave HL := srvAuthApplyResB_lend s E' (kvAuth γr.kv A') γa hM' (srvAuthAtLog_rev_pos γr.kv A') $$ HAr
          ihave HthT : apply.applyTok (GF := etcdDistGF) E' $$ [Hrdk]
          · iunfold apply.applyTok; iexact Hrdk
          have HE'on : E'.authOn = true := by unfold apply.AEnv.authOn; rw [hM']; rfl
          ihave HRS : srvRestM E' γr k0 A' $$ [HRS]
          · first | iexact HRS | (rw [HE'on]; iexact HRS)
          ihave ⟨%tk, #Hpair⟩ := srvRLogLb_ciRow γr.raft A' (ciEff γ' st'.k)
            (by have hp0 : γr.raft.pre = [] := by rw [hraft]
                rw [hci', hp0]; have := uint_nat_eq sv.Metadata'.Index'; have := Hif.len
                simp only [List.length_nil, Nat.zero_add]; omega)
            $$ HA'
          ihave %hbkAt := restModelAt_bk_inv γr k0 A' (by rw [hc0, hraft]; simp) $$ [Hrli HA']
          · iframe Hrli HA'
          imod mergedCreate_window hsh Hp Hr hImg hj hx hSnap hOnPlain hSave hPut hBUR hID hName hSafe
              s γ' ci TM' E' ρ γr b' st' sv.Metadata'.Index' a t A' x' ρ.wait γp ua kv' hbkAt (loopOk_of_L hlo') srvTermPos_of_cluster_holds tk
              auth.authBkts (authBucketsAt (kvAuth γr.kv A'))
              (srvAuthApplyResB s E' (kvAuth γr.kv A')) authBkts_rest (links γr k0 ρ.lw) (prsW γr k0 γ'.ph.ls) (qo := qo)
              (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMs := TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')))
              (TMh := TMht γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')))
              (hCP := hCP γr.raft.raft.cl) (hFz := hFz γr.raft.raft.cl _) (hOb := hOb γr.raft.raft.cl _)
              (row := row) (Ch := Chan γ' ρ.lw)
            $$ [Hst Hbe Happ HKVc HRS Hr1 Hl1 HthT HL]
            with ⟨%be, %dq, %RC, %RC', %RS, %RS', %Qd, Hkc, HRC, Hbeo, Hbs, HRCS, Hback⟩
          · iframe Hpkg Hsrv1 Hkvf' Hkvi' HW' Hr1 Hl1 HthT Hst Hbe Happ HKVc HRS HL Hpair
          iunfold srvGoRes at Hgr
          icases Hgr with ⟨HgrW, HgT⟩
          iunfold taReplayField at HreplayField
          icases HreplayField with ⟨%terms, #Hterms⟩
          (try wp_auto)
          ihave %Hcfgv0 := srvRaftLogInv_cfg γr.raft $$ Hrli
          ihave #HcvIs : epCsSnap γr.raft (uint.nat sv.Metadata'.Index') cs' $$ []
          · iapply epCsSnap_of_voters γr.raft _ cs' Hcfgv0.1 $$ Hcv
          wp_apply (hCM s m sm sv.Metadata'.Term' sv.Metadata'.Index' (ciEff γ' st'.k) terms null cs' fv.lg kv' be dq RC RC'
              RS RS' Qd γr.raft (by rw [hci']; exact Int.le_refl _) hmo.2.1
              (by have h := Hsh.1.2.2.2.2.2.2.1 (Or.inr (Or.inr Hty)); exact ⟨h.1, h.2, Hsh.1.2.2.2.2.2.2.2⟩))
            $$ [Hlr Hkc HRC Hbeo Hbs HRCS Hm HgT]
            as %mg ⟨Hlr, HRS', Hbeo, HgT, %rc, %Dm, %cm, #Hmg, #Hml, #HszC, #Hcsom, %Hcml, Hrs, HQd⟩
          · iframe #; iframe Hlr Hkc HRC Hbeo Hbs HRCS Hm HgT
          ihave Hgr : srvGoRes s $$ [HgrW HgT]
          · iunfold srvGoRes; iframe HgrW HgT
          imod Hback $$ %Dm HRS' HQd Hbeo
            with ⟨%st3, HthT, Hst, Hbe, Happ, HKVc, HRS, #Hmimg, HAr, %Hst3⟩
          simp only [hci']
          ihave HRS : srvRestM E' γr k0 A' $$ [HRS]
          · first | iexact HRS | (rw [← HE'on]; iexact HRS)
          ihave HKV := HKVk $$ HKVc HAr
          iunfold apply.applyTok at HthT
          irename HthT => Hrdk
          iunfold rnRtOk at Hrt
          rw [hγn]
          icases Hrt with ⟨-, (⟨%Hrt0, -⟩ | ⟨%ct, #Hct, %Hnct, %HbootCt, #Hbatch⟩)⟩
          · exfalso
            exact (Hsh.1.2.2.2.1 (by rw [Hty]; simp [MsgSnap, MsgProp, MsgReadIndex,
              MsgTransferLeader])) Hrt0
          ihave #Hcv2 := Hcv
          iunfold epCsVoters at Hcv2
          icases Hcv2 with ⟨%c0, #Hc0, %Hcs0⟩
          ihave %Hcc := csOpt_agree cs' cm c0 $$ [Hcsom Hc0]
          · iframe Hcsom Hc0
          subst Hcc

          ihave %Hcfgv := srvRaftLogInv_cfg γr.raft $$ Hrli
          imod srv_merged_sent γr A' sv.Metadata'.Index' sv.Metadata'.Term' cm γn.id ct sm sn hpos
              hi61 (by have := hmo.2.1; omega) hlenZ hltA γr.raft.raft.cfg Hcfgv.1
              ((GMap.elem_of_subseteq _ _).2 fun _ h => h) (fun _ => rfl) Hcs0 Hty hsn (by word)
              (by have := hnI; have := uint_nat_eq sv.Metadata'.Index'; omega)
            $$ [Hrli HA' Hsm Hct] with #Hsm'
          · iframe Hrli HA' Hsm Hct
          ihave Hmi : |={⊤}=> kvAppliedOn γr.raft γr.kv A' x'
                (kvAuth γr.kv A') (kvLeases γr.kv A') ∗
              □ (srvNet (GF := etcdDistGF) γr.raft.raft).img sv.Metadata'.Index' Dm $$ [Hka]
          · iapply (merged_imageOn s γ' ci TM' E' ρ γr γa sv.Metadata'.Index' A' x' _ Dm hM'
              hlenZ ⟨hc0, hlog0⟩ (links γr k0 ρ.lw) (prsW γr k0 γ'.ph.ls) (CIPc γr.raft.raft.cl) HkS
              (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')))
              (TMht γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index'))))
            iframe Hsrv1 Hka Hmimg; ipureintro
            obtain ⟨r0, hQ, hr⟩ := Hst3.1
            exact authBucketsAt_congr _ Dm r0 hr hQ
          imod Hmi with ⟨Hka, #Himg'⟩
          imod srv_snapStepped_of_sent γr.raft γn.id
            { sm with snap := some (memSnapMade sv.Metadata'.Index' sv.Metadata'.Term' cm []) } Hty $$ Hrli Hsm' with #Hstp
          imod srvMerged_bundle γr.raft.raft m rc sm γn.id cm sv.Metadata'.Index'
              sv.Metadata'.Term' Dm Hty
            $$ [Hml HszC Hsm' Hstp Hrs Himg'] with Hbun
          · iframe Hml HszC Hsm' Hstp Hrs Himg'
          (try wp_auto)
          wp_apply (hSMS s mg m rc fv.lg fv.memberID stg tr γNt SN TSN lidt) $$ [Hgr Hlr Hbun]
            as ⟨Hgr, Hlr⟩
          · iframe #; iframe Hgr Hlr; rw [HγNt]; iframe Hbun
          (try wp_auto)
          have hF3 : loopOkL γ' st3 sv.Metadata'.Index' ∧ ciEff γ' st3.k = sv.Metadata'.Index' :=
            by rw [Hst3.2.2.2]; exact ⟨hlo', hci'⟩
          iapply Hfin $$ %st3 %hF3 Hai Hat Hcs Hss Hst Hbe Happ Hlr Hgr Hrdk HKV Hka HRS Hcursor HbootField Hao
        · (try wp_auto)
          wp_apply (hGTo.1 m (DFrac.own 1) DFrac.discard false sm) $$ [Hm] as Hm
          · iframe #; iframe Hm
          (try wp_auto)
          wp_apply (hRSn γm s sm.msg.To' (W64 2)) $$ []
          · iframe #
          (try wp_auto)
          iapply Hfin $$ %st' %hF Hai Hat Hcs Hss Hst Hbe Happ Hlr Hgr Hrdk HKV Hka HRS Hcursor HbootField Hao
      · itrivial
    iapply BigAndL.bigAndL_nil.2
    itrivial
  · -- `default`
    (try wp_auto)
    iapply Hfin $$ %st' %hF Hai Hat Hcs Hss Hst Hbe Happ Hlr Hgr Hrdk HKV Hka HRS Hcursor HbootField Hao

end X04
end memberPin
end Perennial.EtcdGrove.etcd_dist.Skel

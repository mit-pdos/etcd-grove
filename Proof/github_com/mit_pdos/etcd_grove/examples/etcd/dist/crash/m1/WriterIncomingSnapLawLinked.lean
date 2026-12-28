module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingWalkLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__applySnapshotCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreezeHeld
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingModeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinCommonLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterTimerReturnLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyAllSnapCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClaimSnapLinked
@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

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

/-- The snapshot step needed by the apply loop. It can be used while the
walk and its implementation are still being checked. -/
abbrev snapPinnedLaw (fresh : Bool) [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions] (key : Option GName := none) : Prop :=
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat)
    (γd γf p γil gBoot : GName) (owner : Option GName) (δ : ApplyNames) (ic : Cluster → Prop) (k0 : Nat)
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
    (hMem : membership.RaftCluster.Members.specMem (GF := etcdDistGF) (hG := hG))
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
    (hrbw : receiptBound etcdDistGF ≤ 2 ^ 60)
    (TMo : TMFam etcdDistGF) (TMoh : ApplyNames → TMFam etcdDistGF)
    (Own : w64 → IProp etcdDistGF) (Cb : Nat → IProp etcdDistGF) (Hn : IProp etcdDistGF)
    (s ep ap sn : Loc) (sv : SnapshotM) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp etcdDistGF)
    (E : apply.AEnv etcdDistGF) (ρ : ReqNames) (γr : ReadNames) (ai at0 dsi : w64) (nc : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (ss hk : Loc)
    (hi : uint.Z ai < uint.Z sv.Metadata'.Index')
    (hcsz : storage.csIdCount sv.Metadata'.ConfState' ≤ storage.csIdMax)
    (d : mvcc.KBReal) (D : backend.Data) (lgh : Loc)
    (hkb : E.BkTie = srvBkTie d)
    (hdbo : storage.dbOpensOk) (hsop : storage.snapOpensOk)
    (hP : d.P.Wf ∧ d.P.limit = storage.openLimit cfg ∧ ciKeys d.P ∧ storage.hooksParams d.P)
    (hmmap : storage.openMmapOk cfg)
    (hdd : cfg.DataDir'.length < 2 ^ 60)
    (tI : w64) (hmeta : metaIs D (sv.Metadata'.Index', tI))
    (st : ApplyState) (b : GoInterface)
    (hle : uint.Z (ciEff γ st.k) ≤ uint.Z sv.Metadata'.Index')
    (hp : uint.Z st.p ≤ uint.Z sv.Metadata'.Index')
    (al ast lp cl : Loc) (x : apply.ApplyKV) (A : List EntryModel)
    (r0 : apply.RestM)
    (hRO : srvRestShape E d.γB cl (srvObjsOn al ast lp cl d.be (membership.memUrls (memBoot γr.raft.raft.boot))))
    (A' : List EntryModel) (u : Bool)
    (hxA : x.log = kvModel γr.kv A ∧ x.crev = crevOf γr.kv A)
    (hst : imageStOk (kvModel γr.kv A') (crevOf γr.kv A'))
    (hnl : snapImageLeasesOk E γr A')
    (hbr : mvcc.bridgeParams d.P)
    (hlp : mvcc.leaseParams d.P)
    (γp : WTNames)
    (stp : Loc)
    (i0 J : Fs.Ino)
    (hSdd : (memberPinStore cn dep bl i L γd γf owner δ ic p key).dd = cfg.DataDir')
    (hCb : Cb = (memberPinStore cn dep bl i L γd γf owner δ ic p key).Cb)
    (hHn : Hn = floorNz γf)
    (hnf : cfg.UnsafeNoFsync' = false)
    (halarm : (backend.rbData d.P D).lookup go!"alarm" = some (alarmBk (kvAlarms γr.kv.c0 A')) ∧
      CorruptionCheck.noSpaceOnly (kvAlarms γr.kv.c0 A'))
    (halbi : d.P.has mvcc.alarmBI ∧
      d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧ d.P.has mvcc.authRolesBI)
    (hmbP : d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI)
    (hmemb : ((backend.rbData d.P D).lookup go!"members").isSome ∧
      ((backend.rbData d.P D).lookup go!"members_removed").isSome ∧
      ((backend.rbData d.P D).lookup go!"cluster").isSome)
    (memI : GMap w64 apply.MemberM)
    (himg : membership.clusterImageOk (backend.rbData d.P D) memI)
    (hurl : membership.memUrlsOk (membership.memUrls (memBoot γr.raft.raft.boot)) memI)
    (hmsz : GMap.size memI ≤ 2 ^ 62)
    (hvoters : membership.allVoters memI)
    -- (#102 item 11, 2026-12-22) the image keeps the cluster version (`Recover.spec`'s `clusterVerTie`)
    (hverk : apply.clusterVerIn r0.bk → apply.clusterVerIn (backend.rbData d.P D))
    (γn : NetNames etcdDistGF) (t : Loc) (c : TrN etcdDistGF) (rs : trIds) (dir : w64 → List GoString)
    (ps : List w64) (idm : w64)
    (hdir : γn.dir = dir) (hdok : netDirOk dir) (hps : ∀ f, dir f ≠ [] ↔ f ∈ ps)
    (hlid : c.lid = idm)
    (msi : w64) (cs0 : Loc) (fg : GoInterface) (quota : w64) (wad : time.Duration)
    (hAA' : A <+: A')
    (hiA : uint.Z sv.Metadata'.Index' = uint.Z γr.raft.ai0 + A'.length)
    (hcl : (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = srvClaimM γr A' ∧ mvcc.svKeyOk D))
    (hA' : snapRestImgM γr d.P D A' ∧
      (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem = memI)
    (hcatch : restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A') =
      restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A'))
    (hlease : imageLeasesAtM γr d.P D A')
    (hpre0 : γr.raft.pre = []) (hstart : γr.raft.ai0 = W64 0) (hlmk : E.lm = γr.kv.lm)
    (hany : E.authMode ≠ .any) (hauthI : snapAuthImgM E.authMode γr d.P D A A')
    (γnc : NotifyNames)
    (γw : RNNames etcdDistGF) (q : Qp)
    (hns : ¬ clusterNoSnap γr.raft.raft.cl)
    (rt : w64) (hrt : rt ≠ W64 0)
    (hc0 : γr.kv.c0 = W64 0) (hch : γr.kv.ch0 = apply.alarmChain true false false)
    (hlog0 : γr.kv.log0 = [[], []])
    (reg : GName) (hr : γr.raft.raft = { (memberDataNU cn dep bl i).γ with reg := reg })
    (hγ : γ = δ.withPh γ.ph),
    let S := memberPinStore cn dep bl i L γd γf owner δ ic p key
    let Lk := crLink (GF := etcdDistGF) γr ρ.lw γr.raft.raft.boot.length γil
    let CIP := incomingCIP (GF := etcdDistGF) fresh gBoot ρ.lw γr.raft.raft.cl
    let HkS := crHookAt (GF := etcdDistGF) (incomingTrip fresh ρ.lw) (1 : Qp).half.half
    let IrIn := fun _ : backend.BNames => (iprop(True) : IProp etcdDistGF)
    let QIn := fun (_ : backend.BNames) (_ : w64) => (iprop(True) : IProp etcdDistGF)
    let TMn := incomingTM fresh γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')) ρ.lw IrIn QIn
    let TMnh := heldClaimRow (incomingMeta fresh γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')) ρ.lw) ρ.lw IrIn QIn
    let Chan := fun (α : ApplyNames) (lw : GName) => {srvApi.srvChan (GF := etcdDistGF) α lw with loan := true}
    let be := (SnapshotRow.guarded p hSnap).be
    {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ciRaftTerm γ.ci rt ∗
       □ srvCIPair γr.raft.raft.cl sv.Metadata'.Index' tI ∗
       □ srvRtCert γr.raft.raft.cl sv.Metadata'.Index' rt ∗
       isServerM s γ ci TM E ρ γr (Lk := Lk) (PrW := srvPrI γr γr.raft.raft.boot.length γ.ph.ls) (CIP := CIP)
         (HkS := HkS) (TMs := TMo) (TMh := TMoh) ∗
       taSnapshotAddr ap ↦□ sn ∗ ownSnapM sn DFrac.discard sv ∗
       taNotifycAddr ap ↦□ nc ∗ isNotify2 γnc nc
         (rnSnapSent1 γw.wal γw.walK.γc sv.Metadata'.Index') iprop(True) ∗
       rnWalTokA γw (srvRAddr s) q Own Cb Hn ∗
       notifyRcvN γnc 0 ∗
       epAppliedIAddr ep ↦ ai ∗ epAppliedTAddr ep ↦ at0 ∗ epDiskSnapAddr ep ↦ dsi ∗
       srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗
       threadTok ∗
       srvCfgAddr s ↦□ cfg ∗ zapLoggerOk cfg.Logger' ∗ structFieldRef EtcdServer go!"snapshotter" s ↦□ ss ∗
       structFieldRef EtcdServer go!"beHooks" s ↦□ hk ∗
       snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
       S.Tkn i0 J sv.Metadata'.Index' D ∗
       (∃ (js isrc : Fs.Ino), storage.snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') sv.Metadata'.Index')
         (1 : Qp).half js (fun i' => iprop(⌜i' = isrc⌝)) iprop(True)) ∗
       □ rnSnapInv γw.node γw.id (config.snapDirOf cfg.DataDir') S.γsd S.img S.Rm ∗
       incomingPath (pinTemp L cn dep bl i) (pinPermit L cn dep bl i γd γf key)
          s E.γbe E.γlv cfg.DataDir' J key d.γB ∗ incomingOff E.γbe key ∗
       (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
       ⌜EtcdVerifyOff (GF := etcdDistGF)⌝ ∗
       storage.isBackendHooks hk
         ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
       applyThreadQ γ (1 : Qp).half.half st ∗ applyBackend γ ci b ∗
       srvApplyKVM s E ρ.wait γ ρ.lw x (kvAuth γr.kv A) (be s E ρ.lw) (Chan γ ρ.lw) ∗ srvRestRpM E γr A r0 ∗
       srvRLogLb γr.raft A' ∗
       lease.lessorInv lp (mvccLeases E.γ) ∗ srvLessorAddr s ↦□ lease.lessorIface lp ∗
       lease.lessorModeIs (mvccLeases E.γ) (decide (E.lm = .mono)) ∗
       srvKVAddr s ↦□ E.kv ∗
       mvcc.api.mvccImage D (kvModel γr.kv A') (crevOf γr.kv A') u ∗ E.Cp (crevOf γr.kv A') ∗
       □ (∀ (γB : backend.BNames) (b : Loc), mvcc.keySized γB d.P b) ∗ srvWTPool E γp ∗
       rnStorageAddr (srvRAddr s) ↦□ (interface.mkOk (go.GoType.PointerType
         go_etcd_io.etcd.server.v3.storage.storage.ty) #stp : GoInterface) ∗
       (∃ h : WalH etcdDistGF, isWalStorage (interface.mkOk (go.GoType.PointerType
         go_etcd_io.etcd.server.v3.storage.storage.ty) #stp) h ss) ∗
       srvAlarmStoreAddr s ↦□ al ∗ isAlarmStore al CorruptionCheck.noSpaceOnly ∗
       srvAuthStoreAddr s ↦□ auth.authIface ast ∗ srvClusterAddr s ↦□ cl ∗
       membership.isRaftCluster cl ∗
       (∃ lgc : Loc, membership.rcLgAddr cl ↦□ lgc ∗ zapLoggerOk lgc) ∗
       (∃ cid : w64, membership.clusterCid cl cid) ∗
       rnTransportAddr (srvRAddr s) ↦□ (interface.mkOk (go.GoType.PointerType
         go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport.ty) #t : GoInterface) ∗
       trLive γn t c rs ∗ srvMemberIDAddr s ↦□ idm ∗
       ⌜membersDirOk memI ps dir⌝ ∗
       epMemSnapAddr ep ↦ msi ∗ epConfState ep cs0 ∗ (∃ p : Loc, epReplayConfAddr ep ↦ p) ∗
       srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ fg ∗ isFeatureGate fg ∗
       srvCfgFieldAddr s go!"QuotaBackendBytes" ↦□ quota ∗
       srvCfgFieldAddr s go!"WarningApplyDuration" ↦□ wad ∗
       srvStopChansM (some i0) γr.raft.raft.cl γ d (TMo) (TMoh) ∗ backend.bOpen d.γB (srvOpenQ E.authMode) ∗
       snapAuthResM E.authMode s ast E.RD γr A' ∗
       alarmApplyOk al CorruptionCheck.noSpaceOnly ∗ authApplyOkM E.authMode ast E.RD ∗ lessorApplyOk lp ∗ clusterApplyOk cl ∗
       lease.lessorCfg lp ∗
       lease.lF go!"minLeaseTTL" lp ↦□ ρ.kv.lt.mt ∗
       (∃ n : Loc, membership.rcVersionChangedAddr cl ↦□ n) }}
      (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applySnapshot")) (Val #ep))
        (Val #ap))
    {{ RET #(); ciRaftTerm γ.ci rt ∗
       srvSnapAppliedCrash s ep sv γ ci E ρ γr k0 d A' cfg.DataDir' S γn t c idm lp al ast cl
         Lk (some (1 : Qp).half.half) (fun r _ ls => srvPrI r r.raft.raft.boot.length ls) CIP HkS TMn be Chan TMnh
         (fun B J => incomingPath (pinTemp L cn dep bl i) (pinPermit L cn dep bl i γd γf key)
          s E.γbe E.γlv cfg.DataDir' J key B) ∗
       notifyRcvN γnc 1 ∗ threadTok ∗ epReplayConfAddr ep ↦ (null : Loc) ∗
       rnWalTokA γw (srvRAddr s) q Own Cb Hn }}

end X04
end memberPin
end Perennial.EtcdGrove.etcd_dist.Skel

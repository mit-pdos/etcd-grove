module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingCellLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornDefragBootLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingModeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinnedModeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinnedInstallLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingWalkPostLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingOpenLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyWalkCrash
public import Proof.go_etcd_io.etcd.server.v3.lease.lessor__Recover
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthSrv
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterStageLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SavedHookRun
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingKVLinked
@[expose] public section

set_option linter.unusedSectionVars false
-- (perf, 2026-12-16) the unused-variables linter walked this file's long proofs for seconds on the build's critical path
set_option linter.unusedVariables false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

namespace X04
section incomingMode
open _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] [HasExt idIssueExt]
set_option maxHeartbeats 1800000

theorem incomingCreate_mode [HasExt reflectExt] (fresh : Bool) (cl : Cluster) (lw : GName) (γr : ReadNames) (E : apply.AEnv GF)
    (γA : ApplyNames) (π0 : ApplyPhys) (P : BParams) (D : Data) (W : IProp GF) (Lk : TLink GF)
    (IrB : BNames → IProp GF) (QB : BNames → w64 → IProp GF)
    (Pr : GMap GoString BktData → IProp GF)
    (hMS : bootstrapBackend.metaSnap.lawAt_TM (GF := GF) true) (hrd : γA.rd = true)
    (hm : metaIs D π0.m0) (hr : metaRaftTermOf D = π0.rk0) (hP : ciKeys P)
    (hc : P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hrs : π0.rs = γA.ci.rs) :
    srvLatePub lw γr E ⊢ incomingCreate cl lw γA π0 P D W Lk IrB QB Pr
      (incomingTM fresh cl (some (uint.nat π0.m0.1)) lw IrB QB) := by
  cases fresh
  · iintro -
    ihave Hcr := incomingCreate_rt cl lw γA π0 P D W Lk IrB QB Pr hMS hrd hm hr hP hrs
    iExactEq Hcr; rfl
  · exact incomingCreate_fresh cl lw γr E γA π0 P D W Lk IrB QB Pr hMS hrd hm hr hP hc hrs

theorem incomingTM_access [HasExt reflectExt] (fresh : Bool) (cl : Cluster) (r : Option Nat) (lw : GName) (IrB : BNames → IProp GF)
    (QB : BNames → w64 → IProp GF) (γ : ApplyNames) (γB : BNames) (P : BParams) (Ir : IProp GF)
    (Q : w64 → IProp GF) (mm : MetaCI) :
    incomingTM fresh cl r lw IrB QB γ.ph γB P Ir Q mm ⊢
      batchWrites lw γ.ph.q γ.ph.m0.1 ∗
        (batchWrites lw γ.ph.q γ.ph.m0.1 -∗ incomingTM fresh cl r lw IrB QB γ.ph γB P Ir Q mm) := by
  cases fresh
  · exact rtClaimRow_access cl r lw IrB QB γ γB P Ir Q mm
  · exact freshClaimRow_access cl r lw IrB QB γ γB P Ir Q mm

theorem wp_compactionPostLock_mode [HasExt reflectExt] (fresh : Bool) (g : GName) (q : Qp)
    (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF)
    (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName)
    (hTM : ∀ mm, TM mm ⊢ batchWrites lw γ.ph.q γ.ph.m0.1 ∗ (batchWrites lw γ.ph.q γ.ph.m0.1 -∗ TM mm)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerCI s γ ci cl TRow.triv (crLink γr lw k0 γil) (incomingCIP fresh g lw cl) }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"getTxPostLockInsideApplyHook"))
        (Val #()))
    {{ (fn : GoFunc), RET #fn; ⌜fn ≠ func.nil⌝ ∗ crHookAt (incomingTrip fresh lw) q γ ci cl TM lw #fn }} := by
  cases fresh
  · exact EtcdServer.wp_compactionPostLock g q s γ ci cl TM γr lw k0 γil hTM
  · exact EtcdServer.wp_compactionPostLockFresh g q s γ ci cl TM γr lw k0 γil hTM

theorem incomingCIP_reload [HasExt reflectExt] (fresh : Bool) (g lw : GName) (cl : Cluster)
    (greg gdn : GName) (j tI rt : w64) (hrt : rt ≠ W64 0) (γr : ReadNames) (E : apply.AEnv GF) :
    □ srvCIPair (GF := GF) cl j tI ∗ srvRtCert cl j rt ∗ srvLatePub lw γr E ⊢
      incomingCIP fresh g lw cl greg gdn j tI rt := by
  cases fresh
  · iintro ⟨#Hp, #Hrt, -⟩
    ihave Hsaved := ciSaved_reload g cl greg gdn j tI rt hrt $$ [$Hp $Hrt]
    iExactEq Hsaved; rfl
  · simp only [incomingCIP, ↓reduceIte]
    iintro ⟨#Hp, #Hrt, #Hpub⟩
    iunfold ciSavedFreshAt
    isplitr
    · iapply (ciSaved_reload g cl greg gdn j tI rt hrt); iframe Hp Hrt
    iright; iapply srvLatePub_latePublished lw γr E $$ Hpub

end incomingMode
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

/-- The snapshot walk uses only the store's two tickets, its snapshot
directory and the WAL floor. The choice of writer is made by the caller. -/
abbrev walkPinnedGoal (fresh : Bool) [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat)
    (γf p γil gBoot : GName) (δ : ApplyNames) (S : SrvStore etcdDistGF)
    (key : Option GName := none) (Tn : IProp etcdDistGF := iprop(True))
    (Permit : BNames → IProp etcdDistGF := fun _ => iprop(True)) : Prop :=
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (k0 : Nat)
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
    -- (strict M1) mvcc's laws
    (Hp : mvcc.api.persistent.law (GF := etcdDistGF)) (hsh : mvcc.api.shapes.law (GF := etcdDistGF) (hG := hG))
    (hWA : mvcc.api.mvccW_alloc.law (GF := etcdDistGF))
    (hj : mvcc.api.mvccBackend_join.law (GF := etcdDistGF))
    (s ep ap sn : Loc) (sv : SnapshotM) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp etcdDistGF)
    (E : apply.AEnv etcdDistGF) (ρ : ReqNames) (γr : ReadNames) (ai at0 dsi : w64) (nc : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (ss hk : Loc)
    (hi : uint.Z ai < uint.Z sv.Metadata'.Index')
    (d : mvcc.KBReal) (D : backend.Data) (lgh : Loc)
    (hkb : E.BkTie = srvBkTie d)
    (hdbo : storage.dbOpensOk) (hsop : storage.snapOpensOk)
    (hP : d.P.Wf ∧ d.P.limit = storage.openLimit cfg ∧ ciKeys d.P ∧ storage.hooksParams d.P)
    (hmmap : storage.openMmapOk cfg) (hdd : cfg.DataDir'.length < 2 ^ 60)
    (tI : w64) (hmeta : metaIs D (sv.Metadata'.Index', tI))
    (st : ApplyState) (b : GoInterface)
    (hle : uint.Z (ciEff γ st.k) ≤ uint.Z sv.Metadata'.Index')
    (hp : uint.Z st.p ≤ uint.Z sv.Metadata'.Index')
    (hLR : ∀ D, lease.lessor.Recover.specDomain (GF := etcdDistGF) (hG := hG) D)
    (al ast lp cl : Loc) (x : apply.ApplyKV) (A : List EntryModel)
    (hRO : srvRestShape E d.γB cl (srvObjsOn al ast lp cl d.be (membership.memUrls (memBoot γr.raft.raft.boot))))
    -- (P6.2, 2026-11-03, F9) a mode the server runs in, in place of `hoff`; `Recover` with auth on
    (hany : E.authMode ≠ .any) (hon : E.authMode.isOn = true)
    (hRecOn : E.authOn = true → authRecoverOn.spec (GF := etcdDistGF) (hG := hG))
    -- (the lease-expiry plan's S2–S4, Probe 4, 2026-11-05) the image's lease records `recs`, which
    -- `Recover` restores at the mode `mono` (`Lr` their ids in the caller's order, `reqOf` their
    -- requests), the apply thread's halves of the live set at `L0` and of the ever set at `U`; in a
    -- cluster that grants none, no record, the revocable mode (until then the bucket empty)
    (mono : Bool) (recs : List (w64 × w64 × w64)) (U : List w64) (reqOf : w64 → w64)
    (Lr L0 : List w64)
    (hbe0 : backend.bktEnts (((backend.rbData d.P D).lookup go!"lease").getD ∅) =
      recs.map lease.leaseRecEnc)
    (hrmono : mono = true → ∀ id ∈ L0, id ∈ recs.map (·.1))
    (hrUL : mono = false → ∀ id ∈ recs.map (·.1), id ∈ U → id ∈ L0)
    (hmlg : mono = true → E.lg = true)
    (hreq : ∀ x ∈ recs, sint.Z (reqOf x.1) ≤ sint.Z x.2.1) (hperm : Lr.Perm (recs.map (·.1)))
    (hrem : ∀ x ∈ recs, x.2.2 = W64 0)
    -- (2026-12-09) the records' TTLs at most `MaxLeaseTTL` (`imageLeasesAtT_recs`; `Recover`'s premise)
    (hcap : ∀ x ∈ recs, sint.Z x.2.1 ≤ 946080000)
    (hlgf : E.lg = false → recs = [] ∧ mono = false) (r0 : apply.RestM)
    -- (strict M1, 2026-11-06) the KV at the applied `A`'s model (`kvApplied`'s; the mvcc merge: by
    -- the auth mode), the image recording an unfinished compaction iff `u`. Until then the store's
    -- internals: the watch flag, `watchableStore.Restore` over the backend's own specs, the restored
    -- log `R`, its key image at the records `r`.
    (u : Bool) (hxA : x.log = kvModel γr.kv A ∧ x.crev = crevOf γr.kv A)
    (hbr : mvcc.bridgeParams d.P)
     (hstart : γr.raft.ai0 = W64 0)
    (hSTP : backend.backend.SetTxPostLockInsideApplyHook.spec (GF := etcdDistGF) (hG := hG))
    (hCIg : consistentIndex.ConsistentIndex.spec (GF := etcdDistGF) (hG := hG))
    (γp : WTNames) (hrbw : receiptBound etcdDistGF ≤ 2 ^ 60)
    (stp : Loc)
    -- (M6b-6, crash mode; data-r5 lead 13: over `SrvStore`) the data store `S`, the old backend's inode `i0` in `J`, the
    -- client's index reader the meta bucket's index, the store at the server's data directory, its commit obligation met
    -- at the cluster, its install law
     (i0 J : Fs.Ino)
    (hSdd : (memberDataNU cn dep bl i).dd = cfg.DataDir')
    (hnf : cfg.UnsafeNoFsync' = false)
    (hNAB : schema.NewAlarmBackend.spec (GF := etcdDistGF) (hG := hG))
    (halarm : ((backend.rbData d.P D).lookup go!"alarm").getD ∅ = ∅)
    (halbi : d.P.has mvcc.alarmBI ∧
      d.P.has mvcc.authBI ∧ d.P.has mvcc.authUsersBI ∧ d.P.has mvcc.authRolesBI)
    -- (prove-ps2-members, 2026-11-22) the membership's buckets in the table, for `SetBackend`
    (hmbP : d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI)
    (hlpw : mvcc.leaseParams d.P)
    (hNAuB : schema.NewAuthBackend.spec (GF := etcdDistGF) (hG := hG))
    -- (P6.2, F9) the image's auth facts by the mode (off, `hauthb`), its log `A'`
    (A' : List EntryModel) (hauthI : snapAuthImgM E.authMode γr d.P D A A') (hAA' : A <+: A')
    (ht : E.lpRow ≠ none ∨ E.lm = .revocable → ∀ id, id ∈ (appliedTableM γr A').ids ↔ id ∈ Lr)
    -- (d6 round (B) B2, Finding 13, proposed) the image's committed log ends at the snapshot's index
    (hiA : uint.Z sv.Metadata'.Index' = uint.Z γr.raft.ai0 + A'.length)
    -- (strict M1, 2026-11-06) the image's state reachable and short (`dbImage`'s `imageStOk`; the
    -- mvcc merge: the model by the mode)
    (hst : imageStOk (kvModel γr.kv A') (crevOf γr.kv A'))
    -- (strict M1's, kept by R4; auth-lease S3a, Draft rev 5 §5) the image's history attaches a key
    -- only to a lease `Recover` restores (`specSnapM`'s `hnl` with the image's records)
    (hnl : ∀ (k : GoString) (id : w64),
      mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γr.kv A')) !! ⟨k⟩ = some id → id ∈ Lr)
    (hNMB : schema.NewMembershipBackend.spec (GF := etcdDistGF) (hG := hG))
    (hmemb : ((backend.rbData d.P D).lookup go!"members").isSome ∧
      ((backend.rbData d.P D).lookup go!"members_removed").isSome ∧
      ((backend.rbData d.P D).lookup go!"cluster").isSome)
    (hClose : backend.backend.Close.spec (GF := etcdDistGF) (hG := hG))
    (hCRec : membership.RaftCluster.Recover.spec (GF := etcdDistGF) (hG := hG))
    (memI : GMap w64 apply.MemberM)
    (himg : membership.clusterImageOk (backend.rbData d.P D) memI)
    (hmem : (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem = memI)
    -- (B6′, 2026-12-04, coordinator-E #50 7402647883) the image's members the apply thread's in-memory ones
    -- (`r0`'s) by id and peer URLs: `RaftCluster.Recover.spec`'s premise (its named limit: static membership)
    -- (k0, ledger 2026-12-12, (a′)) the image's members' peer URLs the boot members' (the lock's `U`), and at most
    -- `2^62` of them (`Recover`'s premises; until then `hpeer`, the image's peers `r0`'s)
    (hurl : membership.memUrlsOk (membership.memUrls (memBoot γr.raft.raft.boot)) memI) (hmsz : GMap.size memI ≤ 2 ^ 62)
    -- (#84 (ii), 2026-12-05) and voters: `RaftCluster.Recover.spec`'s premise
    (hvoters : membership.allVoters memI)
    -- (#102 item 11, 2026-12-22) the image keeps the cluster version (`Recover.spec`'s `clusterVerTie`)
    (hverk : apply.clusterVerIn r0.bk → apply.clusterVerIn (backend.rbData d.P D))
    (hRAP : rafthttp.Transport.RemoveAllPeers.spec (GF := etcdDistGF) (hG := hG))
    (hAP : rafthttp.Transport.AddPeer.spec (GF := etcdDistGF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := etcdDistGF) (hG := hG))
    (hMem : membership.RaftCluster.Members.specMem (GF := etcdDistGF) (hG := hG))
    (γn : NetNames etcdDistGF) (t : Loc) (c : TrN etcdDistGF) (rs : trIds) (dir : w64 → List GoString)
    (ps : List w64) (idm : w64)
    (hdir : γn.dir = dir) (hdok : netDirOk dir) (hps : ∀ f, dir f ≠ [] ↔ f ∈ ps)
    (hlid : c.lid = idm)
    (hNUA : EtcdServer.NewUberApplier.spec (GF := etcdDistGF) (hG := hG))
    (msi : w64) (cs0 : Loc) (fg : GoInterface) (quota : w64) (wad : time.Duration)
    (hbuq : apply.backendUnderQuota) (γnc : NotifyNames)
    -- (wal-link L3, 2026-11-19) the raft node's names and the apply thread's share of the WAL (`Release`'s)
    (γw : RNNames etcdDistGF) (q : Qp) (Own : w64 → IProp etcdDistGF) (Cb : Nat → IProp etcdDistGF) (Hn : IProp etcdDistGF)
    -- (2026-11-01, J8a-5) the alarm store's `Get` with no alarm, after its `Recover`
    (hAG : v3alarm.AlarmStore.Get.spec (GF := etcdDistGF) (hG := hG))
    -- (the lease-expiry plan's step 2) the range deleter's argument (the mvcc merge, 2026-11-06:
    -- `lean`'s `watchableStore.Write` and the compacting backend's safe-range specs dropped, the
    -- store's `Write` being `KV.Write.contract` at the handle's type, `shapes.law`)
    (hTODO : traceutil.TODO.spec (GF := etcdDistGF) (hG := hG))
    -- (auth-lease S4 item 7b F4) outside the no-snapshot mode: the lessor window freed before `Recover`
    (hns : ¬ clusterNoSnap γr.raft.raft.cl)
    -- (keepfix (c) step 1) the raft term's mirror, not 0 (after `applyAll`'s `SetRaftTerm`)
    (rt : w64) (hrt : rt ≠ W64 0)
    -- (the claim tie's ghost, ledger 2026-12-07) the apply thread's half of the claim ghost (at any `cw`), and the
    -- image's stored index the end of its log `A'` (`loadLeaseClaim`'s pin, helper (b))
    (cw : w64)
    -- (claim tie step 4, A3) the image's claim key's number the claim of its log (`specSnapM`'s `hcl`)
    (hcl : (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = srvClaimM γr A' ∧ mvcc.svKeyOk D))
    -- (#90 r48) the apply thread's claim the applied log's (`srvRestRpM`'s half, which the caller lends)
    (hcwA : cw = srvClaimM γr A)
    (PrOld : GMap GoString backend.BktData → IProp etcdDistGF)
    -- The old backend retains its own lock predicate through the swap.
    (TMo : TMFam etcdDistGF) (TMoh : ApplyNames → TMFam etcdDistGF)
    (hc0 : γr.kv.c0 = W64 0) (hch : γr.kv.ch0 = apply.alarmChain true false false)
    (hlog0 : γr.kv.log0 = [[], []])
    (hgate : ¬ E.adminGate)
    (reg : GName) (hr : γr.raft.raft = { (memberDataNU cn dep bl i).γ with reg := reg })
    (hγ : γ = δ.withPh γ.ph)
    (hCb : Cb = seamLbStar cn dep i L γf)
    (hHn : Hn = floorNz γf),
    let Lk := crLink (GF := etcdDistGF) γr ρ.lw k0 γil
    let CIP := incomingCIP (GF := etcdDistGF) fresh gBoot ρ.lw γr.raft.raft.cl
    let HkS := crHookAt (GF := etcdDistGF) (incomingTrip fresh ρ.lw) (1 : Qp).half.half
    let IrIn := fun _ : backend.BNames => (iprop(True) : IProp etcdDistGF)
    let QIn := fun (_ : backend.BNames) (_ : w64) => (iprop(True) : IProp etcdDistGF)
    let TMn := incomingTM fresh γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')) ρ.lw IrIn QIn
    {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
       (dghostVar E.γcl (DFrac.own (1 : Qp).half.half) cw ∗ E.LE cw) ∗ srvTag E γr A ∗
       -- (keepfix (c) step 1, #50) the mirror, and the image's stored pair committed: the reload's store
       ciRaftTerm γ.ci rt ∗ □ srvCIPair γr.raft.raft.cl sv.Metadata'.Index' tI ∗
       -- (D1 (b)) the reloaded pair's raft-term certificate (default `True`)
       □ srvRtCert γr.raft.raft.cl sv.Metadata'.Index' rt ∗
       isServerM s γ ci TM E ρ γr (Lk := Lk) (PrW := PrOld) (CIP := CIP) (HkS := HkS) (TMs := TMo) (TMh := TMoh) ∗
       taSnapshotAddr ap ↦□ sn ∗ ownSnapM sn DFrac.discard sv ∗
       taNotifycAddr ap ↦□ nc ∗ isNotify2 γnc nc
         (rnSnapSent1 γw.wal γw.walK.γc sv.Metadata'.Index') iprop(True) ∗
       rnWalTokA γw (srvRAddr s) q Own Cb Hn ∗
       notifyRcvN γnc 0 ∗
       epAppliedIAddr ep ↦ ai ∗ epAppliedTAddr ep ↦ at0 ∗ epDiskSnapAddr ep ↦ dsi ∗
       srvLgReader s ∗ srvBemuReaderAt s E.γbe E.γlv ∗
       srvCfgAddr s ↦□ cfg ∗ zapLoggerOk cfg.Logger' ∗ structFieldRef EtcdServer go!"snapshotter" s ↦□ ss ∗
       structFieldRef EtcdServer go!"beHooks" s ↦□ hk ∗
       snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
       -- (wal-link L2, T1) the file taken from the directory with the removal counter sealed in
       -- (M6b-6) the live take, code's share of the backend path's claim, the client's payload at the image, the client's
       -- certificate law at the apply protocol's lock (`applySnapshot.specSnapM (some _)`'s rows)
       S.Tkn i0 J sv.Metadata'.Index' D ∗
       (∃ (js isrc : Fs.Ino), storage.snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') sv.Metadata'.Index')
         (1 : Qp).half js (fun i' => iprop(⌜i' = isrc⌝)) iprop(True)) ∗
       □ snapDirInvH (config.snapDirOf cfg.DataDir') S.γsd S.img S.Rm ∗
       incomingPath Tn Permit s E.γbe E.γlv cfg.DataDir' J key d.γB ∗ incomingOff E.γbe key ∗
       (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
       -- (sweep repairs 1, B4) `ETCD_VERIFY` off (`OpenSnapshotBackend`'s `openPre`)
       ⌜EtcdVerifyOff (GF := etcdDistGF)⌝ ∗
       storage.isBackendHooks hk
         ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
       applyThreadQ γ (1 : Qp).half.half st ∗ applyBackend γ ci b ∗
       srvApplyKVM s E ρ.wait γ ρ.lw x (kvAuth γr.kv A)
         ((SnapshotRow.guarded p hSnap).be s E ρ.lw) {srvApi.srvChan γ ρ.lw with loan := true} ∗ E.RO r0 ∗
       apply.ltHalf E L0 ∗ apply.everOwn E U ∗
       -- (in the monotone mode, every id of `U` live: `ever_live_modeM`)
       □ (⌜mono = true → ∀ u ∈ U, u ∈ L0⌝ -∗
         [∗list] x ∈ recs, ⌜x.1 ∉ U⌝ ∨ lease.leaseReqIs (mvccLeases E.γ) x.1 (reqOf x.1)) ∗
       □ ([∗list] id ∈ recs.map (·.1), lease.leaseGranted (mvccLeases E.γ) id) ∗
       lease.lessorInv lp (mvccLeases E.γ) ∗ srvLessorAddr s ↦□ lease.lessorIface lp ∗
       lease.lessorModeIs (mvccLeases E.γ) mono ∗
       -- (2026-11-04, the lease-expiry plan's step 2) the lessor's configuration (`minLeaseTTL`, for
       -- `Recover`'s TTLs)
       lease.lessorCfg lp ∗
       -- (#90 pg66, S8c's (B), ledger pg65 (R1)) the lessor's minimum TTL, the cluster's, and the records' TTLs the
       -- server's TTL pin's (`srvWlt`; `applySnapshot`'s `snap_ttlPin` at the image's log), for `Recover`'s wand
       lease.lF go!"minLeaseTTL" lp ↦□ ρ.kv.lt.mt ∗
       □ (∀ (γl : GName) (id tr : w64), ⌜(id, tr) ∈ recs.map (fun x => (x.1, x.2.1))⌝ -∗
         srvWlt ρ.kv γl id (sint.Z (lease.grantTTL ρ.kv.lt.mt tr))) ∗
       -- (strict M1, 2026-11-06) the KV the store's handle, mvcc's image of the image's model, its
       -- compaction revision's permit (until then the KV's closer, its close right now `mvccOpen E.γ`; the
       -- watchable store, `certOk`, the restored log's receipt, the permits at the records)
       srvKVAddr s ↦□ E.kv ∗
       mvcc.api.mvccImage D (kvModel γr.kv A') (crevOf γr.kv A') u ∗
       E.Cp (crevOf γr.kv A') ∗
       □ (∀ (γB : backend.BNames) (b : Loc), mvcc.keySized γB d.P b) ∗ srvWTPool E γp ∗
       rnStorageAddr (srvRAddr s) ↦□ (interface.mkOk (go.GoType.PointerType
         go_etcd_io.etcd.server.v3.storage.storage.ty) #stp : GoInterface) ∗
       (∃ h : WalH etcdDistGF, isWalStorage (interface.mkOk (go.GoType.PointerType
         go_etcd_io.etcd.server.v3.storage.storage.ty) #stp) h ss) ∗
       srvAlarmStoreAddr s ↦□ al ∗ isAlarmStore al (· = []) ∗
       srvAuthStoreAddr s ↦□ auth.authIface ast ∗ srvClusterAddr s ↦□ cl ∗
       membership.isRaftCluster cl ∗
       -- (premise-fixes-6) the cluster's logger, a zap logger (`RaftCluster.Recover`'s)
       (∃ lgc : Loc, membership.rcLgAddr cl ↦□ lgc ∗ zapLoggerOk lgc) ∗
       -- (recover-proof, 2026-12-04, coordinator-E #50 7424945860) the cluster id, read-only (`Recover`'s
       -- member loop logs it): the apply thread's (`srvApRes`'s `rcCidAddr`)
       (∃ cid : w64, membership.clusterCid cl cid) ∗
       rnTransportAddr (srvRAddr s) ↦□ (interface.mkOk (go.GoType.PointerType
         go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport.ty) #t : GoInterface) ∗
       trLive γn t c rs ∗ srvMemberIDAddr s ↦□ idm ∗
       -- (2026-12-11: until then the persistent `srvMembersDir cl ps dir`, false) the image's members the directory's
       ⌜membersDirOk memI ps dir⌝ ∗
       epMemSnapAddr ep ↦ msi ∗ epConfState ep cs0 ∗ (∃ p : Loc, epReplayConfAddr ep ↦ p) ∗
       srvCfgFieldAddr s go!"ServerFeatureGate" ↦□ fg ∗ isFeatureGate fg ∗
       srvCfgFieldAddr s go!"QuotaBackendBytes" ↦□ quota ∗
       srvCfgFieldAddr s go!"WarningApplyDuration" ↦□ wad ∗
       srvStopChansM (some i0) γr.raft.raft.cl γ d TMo TMoh ∗ backend.bOpen d.γB (srvOpenQ E.authMode) ∗
       -- (2026-11-02, the backend-auth-split stage) the apply thread's token, for the pooled
       -- readers of the new backend (the alarm store's, the auth store's and the cluster's
       -- `Recover`) and (strict M1) the store's `Restore`, given back
       threadTok ∗
       snapAuthResM E.authMode s ast E.RD γr A' ∗ srvRLogLb γr.raft A' }}
      (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applySnapshot")) (Val #ep))
        (Val #ap))
    {{ RET #(); incomingWalkPost s ep sv γ ci E ρ γr d D A' x cfg.DataDir' hk S γn t c idm lp al ast cl memI
        quota wad Lr recs U reqOf fresh k0 γil gBoot p IrIn QIn
        (fun B J => incomingPath Tn Permit s E.γbe E.γlv cfg.DataDir' J key B) ∗ notifyRcvN γnc 1 ∗ threadTok ∗ epReplayConfAddr ep ↦ (null : Loc) ∗ rnWalTokA γw (srvRAddr s) q Own Cb Hn ∗
        ciRaftTerm γ.ci rt ∗ (dghostVar E.γcl (DFrac.own (1 : Qp).half.half) (srvClaimM γr A') ∗ E.LE (srvClaimM γr A')) }}

/-- While the caller builds the restart and live ticket proofs, the walk
can be checked against the three operations on a snapshot in flight. -/
theorem etcdserver.EtcdServer.applySnapshot.wp_proofWalkCore [HasExt reflectExt] (fresh : Bool) [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    [bkSem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions] :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (cn : ClusterNames) (dep : Deployment) (bl : List LogEntry) (i : Nat)
    (γf p γil gBoot : GName) (δ : ApplyNames) (S : SrvStore etcdDistGF)
    (key : Option GName) (Tn : IProp etcdDistGF) (Permit : BNames → IProp etcdDistGF)
    (hdrop : ∀ B k, key = some k → Permit B ⊢ bornWriteB γf (some k))
    (hget : ∀ (B : BNames) (I J : Ino) (a : w64) (k : GName), key = some k →
      B.db.ns = dbNs (config.backendPathOf (memberDataNU cn dep bl i).dd) →
      ⊢ S.Tk B I J a ∗ bornWriteB γf (some k) -∗ |NC={⊤}=> S.Tk B I J a ∗ Permit B)
    (hRead : ∀ (old J : Ino) (j : w64) (D : Data),
      S.Tkn old J j D ⊢ ⌜δ.rd = true⌝ ∗ S.Tkn old J j D)
    (hImage : ∀ (old J : Ino) (j : w64) (D : Data),
      S.Tkn old J j D ⊢ srvImageM (memberClD cn dep bl).γ j D ∗ S.Tkn old J j D)
    (hInstall : ∀ (π : ApplyPhys) (j : w64) (J old : Ino) (D : Data)
    (γo : VDB) (F : Ino → IProp etcdDistGF) (hlive : Robust.dbLive D),
    let C := memberDataNU cn dep bl i
    let Wlb := seamLbStar cn dep i L γf
    let path := config.backendPathOf C.dd;
    let E := ((⊤ ∖ ↑ciN) ∖ ↑dataBN) ∖ ↑cmtN;
    ⊢ dghostVar π.wr (DFrac.own 1) false -∗
      □ Wlb (uint.nat j) -∗ □ floorNz γf -∗
      (∃ m : Membership, confAt C.γ.cl (uint.nat j) m ∗ confRowW C.γ.cl j D m) -∗
      withBornWriteB γf key (S.Tkn old J j D) -∗
      |==> ∃ (g : DataGB) (ρ0 γt γc ρ gic gout : GName) (Qr : Ino → IProp etcdDistGF)
               (Qu Qo : Option (Nat × Nat × Ino) × Ino → IProp etcdDistGF),
        ⌜gnAtB g γf⌝ ∗ bootClosed g.γb ∗
        ghostVar p (1 : Qp).half ρ0 ∗ ⌜∀ y, (Qo y ⊢ srvRetired ρ0)⌝ ∗
        renStep (snap.snapDBPath (config.snapDirOf C.dd) j) path γo
          (some (1 : Qp).half) (some srvRowShare) J F Qr ∗
        (∀ is : Ino, fileAtID path srvRowShare is J Qr -∗ £ 3 -∗
          ∀ (P : BParams) (W Pk : BNames → IProp etcdDistGF),
          newFileM path false D Qu Qo P W Pk
            (pendingMd C γc g.γb ρ (some (uint.nat j)) δ π (1 : Qp).half.half gic gout γt)) ∗
        (∀ (i : Ino) (γB : BNames) (P : BParams) (W Pk Pkh : BNames → IProp etcdDistGF)
            (Pr : BNames → GMap GoString BktData → IProp etcdDistGF) (Hk : BNames → Data → IProp etcdDistGF)
            (ψ : ApplyPhys) (Lk : TLink etcdDistGF) (s : ApplyState),
          inv applyN (consInv (δ.withPh ψ) TRow.triv Lk) -∗
          openOutMH path γB P W Pk Pkh false Qo i
            (pendingMd C γc g.γb ρ (some (uint.nat j)) δ π (1 : Qp).half.half gic gout γt) Pr Hk -∗
          applyThreadQ (δ.withPh ψ) (1 : Qp).half.half s -∗
          |NC={⊤ ∖ ↑ciN, E}=> srvRetired ρ0 ∗ applyThread (δ.withPh ψ) s ∗ dghostVar π.wr (DFrac.own 1) false ∗
            (ghostVar δ.cur (1 : Qp).half.half (futPhys π γB) ={E, ⊤ ∖ ↑ciN}=∗
              ((applyRegd (δ.withPh (futPhys π γB)) ∗ ghostVar p (1 : Qp).half ρ) -∗ withBornWriteB γf key (S.Tk γB i J j)) ∗
              onFs (nameAtFQJ path srvRowShare i J) ∗ backend.inoCur γB.db (1 : Qp).half.half i ∗
              □ (∀ k : w64, ⌜uint.nat k ≤ uint.nat j⌝ -∗ S.Rm k)))),
    walkPinnedGoal L fresh cn dep bl i γf p γil gBoot δ S key Tn Permit := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cn dep bl i γf p γil gBoot δ S key Tn Permit hdrop hget hRead hImage hInstall
  unfold walkPinnedGoal
  intro k0 hSnap Hr hIES hLg hInfo hLLC hLD hRTx hrRL hrRU hrUR
    hU64 hGI hGT hOSB hOn hSave hPut hBUR hID hName hSafe Hp hsh hWA hj s ep ap sn sv γ ci TM E ρ γr ai
    at0 dsi nc cfg ss hk hi d D lgh hkb hdbo hsop hP hmmap hdd tI hmeta st b hle hp hLR al ast lp cl x A hRO
    hany hon hRecOn mono recs U reqOf Lr L0 hbe0 hrmono hrUL hmlg hreq hperm hrem hcap hlgf r0 u hxA hbr
    hstart hSTP hCIg γp hrbw stp i0 J hSdd hnf hNAB halarm halbi hmbP hlpw hNAuB A' hauthI hAA' ht hiA hst
    hnl hNMB hmemb hClose hCRec memI himg hmem hurl hmsz hvoters hverk hRAP hAP hMID hMem γn t c rs dir ps idm
    hdir hdok hps hlid hNUA msi cs0 fg quota wad hbuq γnc γw q Own Cb Hn hAG hTODO hns rt hrt cw hcl hcwA
    PrOld TMo TMoh hc0 hch hlog0 hgate reg hr hγ hCb hHn Lk CIP HkS IrIn QIn TMn
  subst Hn
  wp_start as ⟨⟨Hclh, Hle⟩, Htag, Hrtm, #HcpI, #HrtC, #Hsrv, #Hsn, #Hsnap, #Hnc, #Hncb, HwT, Hrcv, Hai, Hat, Hdsi, Hlr, Hbr, #Hcfg, #Hcfgl, #Hssf, #Hhkf, #Hiss, HLT, ⟨%js, %isrc, HSsrc⟩, #Hsdinv, Hpath, #HdfOff, #Hfg, #Hvoff, #Hbh, Hst, Hab, HKV, HRS, HL0, HEv0, #HRqs, #HGrs, #Hlinv, #Hlpf, #Hlrev, #Hlcfg, #HlMtW, #HWltR, #Hkvf, #Him, HCp, #HkSz, #HWP, #Hstpf, #Hsws, #Half, #HisAl, #Haustf, #Hclf, #Hirc, #Hclgz, #Hcidc, #Htrf, Htlive, #Hmidf, %Hmembers, Hmsi, Hcs0, ⟨%boot, Hboot⟩, #Hfgf, #Hfgok, #Hqbf, #Hwadf, #HoSC, HoOh, HthT, HauR, #HA'⟩
  ihave #Hsrv' := Hsrv
  iunfold isServerM at Hsrv'
  icases Hsrv' with ⟨-, -, -, ⟨%sfv, #Hfl⟩, #Hatm, -⟩
  iunfold srvFieldsAtM at Hfl
  icases Hfl with ⟨#Hlgf, #Hlgz, -⟩
  ihave %Hlgnn := zapLoggerOk_ne_null _ $$ Hlgz
  ihave Hinit : (srvInit : IProp etcdDistGF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, -, -, -, ⟨%gg, #Hgg, #Hggs⟩, -⟩
  ihave #Hzap : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hpbpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Hsnap' := Hsnap
  iunfold ownSnapM at Hsnap'
  icases Hsnap' with ⟨%sds, %smp, %suf, %Hsnn, #HsD, #Hsd, #HsM, #Hsm, #Hspb⟩
  ihave #Hrpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply hIES sn DFrac.discard (some sv) $$ [$Hrpkg] as %b ⟨%Hb, -⟩
  · simp only [snapOpt]; iexact Hsnap
  simp only [Option.elim] at Hb
  subst Hb
  have hne : sv.Metadata'.Index' ≠ W64 0 := by intro h; rw [h] at hi; word
  simp only [hne, decide_false]
  (try wp_auto)
  iunfold go_etcd_io.etcd.server.v3.storage.mvcc.gaugeSpec at Hggs
  icases Hggs with ⟨#HInc, #HDec, -⟩
  wp_apply HInc
  (try wp_auto)
  wp_apply hLg s sfv.lg $$ [Hlr] as ⟨-, Hlr⟩
  · iframe #; iframe Hlr
  (try wp_auto)
  -- the "applying snapshot" log
  wp_apply hU64 as %fl1 -
  wp_apply hU64 as %fl2 -
  wp_apply hGI $$ [Hsm] as -
  · iframe #
  wp_apply hU64 as %fl3 -
  wp_apply hGT $$ [Hsm] as -
  · iframe #
  wp_apply hU64 as %fl4 -
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [fl1, fl2, fl3, fl4]
  isplitr
  · ipureintro; rfl
  iintro %fsl1 ⟨-, -⟩
  (try wp_auto)
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  -- `if GetIndex() <= ep.appliedi { Panic }`: not taken
  wp_apply hGI $$ [Hsm] as -
  · iframe #
  (try wp_auto)
  wp_if_destruct
  · exfalso; word
  (try wp_auto)
  -- `<-toApply.notifyc`: raft persisted the snapshot
  wp_apply wp_notify2_receive1 γnc nc (rnSnapSent1 γw.wal γw.walK.γc sv.Metadata'.Index')
      iprop(True) $$ [Hrcv] as ⟨Hrcv, #HS1⟩
  · iframe #; iexact Hrcv
  iunfold rnSnapSent1 at HS1
  icases HS1 with ⟨⟨%iw, %mw, #Hwrec, %Hmw⟩, -, #HcLb, #Hnz⟩
  (try wp_auto)
  ihave #HsrvCI := Hsrv
  iunfold isServerM at HsrvCI
  icases HsrvCI with ⟨-, #HCI, -, -⟩
  iunfold isServerCI at HCI
  icases HCI with ⟨#Hcif, #Hisci, #Hinv, #Hend⟩
  ihave #Hcipkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  -- `s.bemu.Lock()`: `bemu`'s whole lock invariant
  ihave #Hsync : isPkgInit (PROP := IProp etcdDistGF) pkg_id.sync $$ []
  · iPkgInit
  iunfold srvBemuReaderAt at Hbr
  wp_apply (lc := 5) sync.RWMutex.wp_Lock $$ [$Hbr] as ⟨Hbl, Hbm⟩
  ihave HKV := (srvApplyKVM_open s E ρ.wait x (kvAuth γr.kv A) ((SnapshotRow.guarded p hSnap).be s E ρ.lw)
    { srvApi.srvChan γ ρ.lw with loan := true } (γA := γ) (lw := ρ.lw)).1 $$ HKV
  icases HKV with ⟨%ua, Hua, #Hufor, HaKV, Hbo, Hrev, Hauar, ⟨%w0, %RD0, #Hwf, #Hwok, HRD0⟩, Hrdat⟩
  imod (lc_fupd_elim_later (E := ⊤) (P := bemuP s E.γbe E.γlv 1)) $$ Hlc4 Hbm with Hbm
  imod incomingBegin Tn Permit s cfg.DataDir' J E ρ.lw d key γf p hSnap hkb (hdrop d.γB)
    $$ [$Hpath $HdfOff $Hbm $Hbo $Hlc5] with ⟨Hpath, Hwrite, Hbo, HheldDf⟩
  (try wp_auto)
  -- The incoming lock has separate held and released resources. The new backend
  -- and its timer use the same pin as the ticket taken by applyAll.
  let C0 := memberDataNU cn dep bl i
  let CR := { C0 with γ := γr.raft.raft }
  have hddC : (memberDataNU cn dep bl i).dd = cfg.DataDir' := hSdd
  have hclEq : γr.raft.raft.cl = C0.γ.cl := by rw [hr]
  ihave #HsrvIn := Hsrv
  iunfold isServerM at HsrvIn
  icases HsrvIn with ⟨-, -, #HpubIn, -⟩
  ihave #HpubCopy := HpubIn
  iunfold srvLatePub at HpubCopy
  icases HpubCopy with ⟨%nmIn, #HlateIn, %hnmIn⟩
  have hbase : γr.raft = lateRN γr.raft.raft nmIn := by
    unfold lateRN
    rw [hnmIn.2.2.1, hnmIn.2.2.2]
  ihave #HatmIn := Hatm
  iunfold srvAtomicsM at HatmIn
  icases HatmIn with ⟨-, -, #HkviIn⟩
  ihave #HkvAll := HkviIn
  iunfold srvKVInvsU at HkviIn
  icases HkviIn with ⟨#HpartsIn, -⟩
  iunfold srvKVInvs at HpartsIn
  icases HpartsIn with ⟨#HkvIn, -, #HlogIn, -, #HstoreIn, %hwIn, %hnxIn, %hmodeIn, -⟩
  have hpre : γr.raft.pre = [] := hmodeIn.2.1
  have hraft : γr.raft = ⟨γr.raft.raft, [], W64 0⟩ := by rw [← hpre, ← hstart]
  icases kvInv_mt γr.raft γr.kv $$ HkvIn with %hmtIn
  have hpin : kvPin γr.raft.raft γr.kv := ⟨hc0, hch, hlog0, hmtIn⟩
  ihave HstoreFor : srvApi.kvStoreInv E.kv E.γ γr true nmIn.γs $$ []
  · rw [hnmIn.1, srvApi.kvStoreInv_eq]
    iExactEq HstoreIn
    rw [hnxIn, hwIn.2] <;> rfl
  have hreadIn := hRead i0 J sv.Metadata'.Index' D
  icases hreadIn $$ HLT with ⟨%hrd0, HLT⟩
  have hrdIn : γ.rd = true := by rw [hγ]; exact hrd0
  icases hImage i0 J sv.Metadata'.Index' D
    $$ HLT with ⟨#Himg0, HLT⟩
  ihave #HimgIn : srvImageM γr.raft.raft sv.Metadata'.Index' D $$ []
  · rw [hr]; iExactEq Himg0; rfl
  imod hWA with ⟨%gx', HwReg, HlateW⟩
  imod (ghostVar_alloc (GF := etcdDistGF) sv.Metadata'.Index') with ⟨%γmt0, Hmt0⟩
  imod (dghostVar_alloc (GF := etcdDistGF) false) with ⟨%γwr0, Hwr0⟩
  imod (lsOwn_alloc (GF := etcdDistGF) (uint.nat sv.Metadata'.Index')) with ⟨%γls0, Hls0, HlsOpen⟩
  imod (incomingWrites_alloc (GF := etcdDistGF) ρ.lw sv.Metadata'.Index') with ⟨%γq0, Hq0⟩
  imod (token_alloc (GF := etcdDistGF)) with ⟨%γpd0, Hpd0⟩
  -- (claim tie step 4) the new backend's claim ghost, at the image's claim
  imod (dghostVar_alloc (GF := etcdDistGF) (claimOfP d.P D)) with ⟨%γck0, Hck0⟩
  let π0 : ApplyPhys := ⟨γmt0, γwr0, γpd0, (sv.Metadata'.Index', tI), γmt0, γmt0, γmt0, metaRaftTermOf D, γck0, γls0, γq0, γmt0, default, (d.BT, d.hookMax, d.limit), γ.ci.rs⟩
  -- (keepfix (c) S5) the image's stored pair, committed (the reload's and the new lock's row)
  ihave #HpairI : iprop(⌜π0.m0.1 = W64 0⌝ ∨ □ srvCIPair γr.raft.raft.cl π0.m0.1 π0.m0.2) $$ []
  · iright; iexact HcpI
  let s' : ApplyState := ⟨W64 0, sv.Metadata'.Index', sv.Metadata'.Index', false⟩
  let n0 := { d with gx := gx', cm := true }
  let tagIn := some (uint.nat sv.Metadata'.Index')
  let WIn := fun _ : backend.BNames => mvcc.api.mvccW (GF := etcdDistGF) gx'
  let GIn := fun (_ : backend.BNames) (_ : backend.Data) => (iprop(True) : IProp etcdDistGF)
  let TMin := incomingTM fresh γr.raft.raft.cl tagIn ρ.lw IrIn QIn
  let PrNew := srvPrI (GF := etcdDistGF) γr k0 π0.ls
  let PrIn := fun _ : backend.BNames => PrNew
  let PkIn := incomingPk γ π0 d.P TMin
  let PkhIn := incomingHeld (incomingMeta fresh γr.raft.raft.cl tagIn ρ.lw) γ π0 d.P ρ.lw IrIn QIn
  let HkIn := incomingCert (GF := etcdDistGF) γr k0 γ π0 d.P
  let KIn := snapOpenKR_TM TMin γ π0 d.P D IrIn QIn PrIn
  have hMS : bootstrapBackend.metaSnap.lawAt_TM (GF := etcdDistGF) true :=
    bootstrapBackend.metaSnap_rdTrue_TM hRTx hrRL hrRU hrUR
      (backend.readTx.UnsafeRange.wp_proofBL backend.baseReadTx.wp_UnsafeRange) hID hName hSafe
  ihave Hcreate := incomingCreate_mode fresh γr.raft.raft.cl ρ.lw γr E γ π0 d.P D (mvcc.api.mvccW gx')
    Lk IrIn QIn PrNew hMS hrdIn hmeta rfl hP.2.2.1 (KBReal_claimHk d) rfl $$ HpubIn
  ihave #Hspkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  ihave #Hbpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hschpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #HtpS := isServerM_termPos srvTermPos_of_cluster_holds s γ ci TM E ρ γr Lk PrOld (CIP := CIP) (HkS := HkS) (TMs := TMo) (TMh := TMoh) $$ Hsrv
  ihave #Hhooks := incomingHooks fresh gBoot hOn hSave hPut hBUR hID hName hSafe
    γ π0 ci d.P (mvcc.api.mvccW gx') hk lgh hP.2.2.1 hP.2.2.2 (KBReal_claimHk d)
    γr k0 ρ.lw γil IrIn QIn (by intro _; iintro !> %a %b %_ -; imodintro; itrivial)
    $$ []
  · iframe Hspkg Hbpkg Hschpkg Hcipkg Hbh
    isplitr; · iExactEq Hisci; rfl
    isplitr; · iexact HtpS
    isplitr; · iExactEq Hinv; rfl
    iexact HlogIn
  ihave %Htb0 : ⌜threadBound etcdDistGF ≤ backend.rdPoolN⌝ $$ [Hsrv]
  · iunfold isServerM at Hsrv
    icases Hsrv with ⟨-, -, -, -, -, -, -, %h, -⟩
    ipureintro; exact h
  haveI : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by unfold backend.rdPoolN at Htb0; omega⟩
  -- (#30, 2026-11-22) and its receipt bound, `backend.New`'s
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨hrbw⟩
  -- (bootstrap restart S4-A) the metadata at its wire content, `OpenSnapshotBackend`'s
  ihave ⟨%smo, #Hsmo, %hsmo⟩ := smOpt_smOptCC smp DFrac.discard sv.Metadata' $$ Hsm
  -- The first notify already certifies this snapshot. The rename can
  -- become durable before Release, so supply the receipt at install.
  iunfold rnWalTokA at HwT
  icases HwT with ⟨%st0, #Hst0, Hwo, Hwap, #Hdur, Hrdw, #Hsave, #Hsdo, %Hsdo1, #Hcb, #HbcA, #Hhn⟩
  -- The WAL may have been empty at startup. The first notification now supplies
  -- the handed prefix for this snapshot, so installation can raise the floor.
  iunfold walHandedNz at Hnz
  icases Hnz with ⟨%handed, #Hhand, %hneHand⟩
  ihave Hfloor : iprop(□ floorNz γf) $$ []
  · iintro !>; iapply Hhn $$ %handed Hhand %hneHand
  ihave HCbS : iprop(□ seamLbStar cn dep i L γf (uint.nat sv.Metadata'.Index')) $$ []
  · iintro !>; ihave Hcb1 := Hcb $$ HcLb; iExactEq Hcb1; rw [hCb] <;> rfl
  have hjpos : 0 < uint.nat sv.Metadata'.Index' := by word
  have hDl : Robust.dbLive D := dbLive_of_metaIs hmeta hne
  imod snap_confRows Lk s γ ci TM E ρ γr sv.Metadata'.Index' d.P D A' memI hiA hmemb.1 himg hmem hvoters PrOld
      (CIP := CIP) (HkS := HkS) (TMs := TMo) (TMh := TMoh)
    $$ Hsrv HA' with Hrows
  isimp only [hclEq] at Hrows
  have hI := hInstall π0 sv.Metadata'.Index' J i0 D
    d.γB.db (fun i' => iprop(⌜i' = isrc⌝)) hDl
  dsimp only at hI
  rw [hddC] at hI
  ihave HLT := (withBornWriteB_sep γf key (S.Tkn i0 J sv.Metadata'.Index' D)).2 $$ [$HLT $Hwrite]
  imod hI $$ Hwr0 HCbS Hfloor Hrows HLT with
    ⟨%gD, %ρ0, %γtIn, %γcIn, %ρIn, %gic, %gout, %Qr, %Qu, %Qo,
      %hgnIn, #HbootIn, Hpin0, %hret, Hren, Hnf, Hout⟩
  let bm := pendingMd (GF := etcdDistGF) C0 γcIn gD.γb ρIn tagIn δ π0 (1 : Qp).half.half gic gout γtIn
  have hmd : pendingMd (GF := etcdDistGF) CR γcIn gD.γb ρIn tagIn γ π0 (1 : Qp).half.half gic gout γtIn = bm := by
    unfold CR bm
    rw [hr, hγ]
    rfl
  let JIn := incomingTicket (GF := etcdDistGF) γ π0 n0 D E.γs γr ρ.lw s' E.γ ρIn
  icases Hvoff with %hvIn
  icases incomingOpenReady Hp Hr cfg (storage.hooksIface hk) E.kv E.γ γr true nmIn hbase hnmIn.2.1
      fresh k0 ρ.lw γil γ π0 n0 D hmeta IrIn QIn CR γcIn gD.γb ρIn gic gout γtIn hraft hpin
      ⟨hdbo, hmmap, KBReal_WfAt d hP.1 hmeta hcl.2, hP.2.1, hdd⟩ hvIn hP.2.2.1 hbr (KBReal_claimHk d) (schema.kb_RB d)
      s' rfl (by rw [metaIdx_of_metaIs hmeta]; exact hjpos)
    $$ [Hcreate] [Hpkg] [HpairI] [Hinv] [Hpd0] [Hmt0] [Hck0] [HlateW] [] [] [Hq0] [HimgIn] [HlogIn] [HkvIn] [HlsOpen] [Hcfgl] [Hfg] [Hhooks] [HbootIn] [HstoreFor] [HlateIn] with ⟨Hlast, HopenPre⟩
  · iExactEq Hcreate; rfl
  · iExactEq Hpkg; rfl
  · iExactEq HpairI; rfl
  · iExactEq Hinv; rfl
  · iExactEq Hpd0; rfl
  · iExactEq Hmt0; rfl
  · iExactEq Hck0; rfl
  · iExactEq HlateW; rfl
  · iintro %_; itrivial
  · iintro %_; itrivial
  · iExactEq Hq0; rfl
  · iExactEq HimgIn; rfl
  · iExactEq HlogIn; rfl
  · iExactEq HkvIn; rfl
  · iExactEq HlsOpen; rfl
  · iExactEq Hcfgl; rfl
  · iExactEq Hfg; rfl
  · iExactEq Hhooks; rfl
  · iExactEq HbootIn; rfl
  · iExactEq HstoreFor; rfl
  · iExactEq HlateIn; rfl
  icombine Hlc1 Hlc2 as Hlc12
  icombine Hlc12 Hlc3 as Hlc123
  wp_apply hOSB GIn cfg ss sn smp hk DFrac.discard DFrac.discard sv.Metadata' smo d.P D
      WIn PkIn PkhIn (fun a => iprop(KIn a ∗ JIn a)) d.γB.db iprop(True) (1 : Qp).half (some (1 : Qp).half) js
      (fun i' => iprop(⌜i' = isrc⌝)) srvRowShare (some srvRowShare) J
      (fun _ => bm) Qu Qo Qr PrIn HkIn (incomingHeld_release fresh γr.raft.raft.cl tagIn γ π0 d.P ρ.lw IrIn QIn)
      hdd hsmo.1 Robust.srvRowShare_fracRest Robust.srvRowShare_fracRest
      $$ [HSsrc Hpath HopenPre Hren Hnf Hlc123]
    as %be %err ⟨-, -, Hres⟩
  · iframe #; iframe HSsrc Hpath
    isplitl [HopenPre]
    · iintro %isR
      iExactEq HopenPre
      rw [hmd, hnmIn.1] <;> rfl
    isplitl [Hren]
    · iintro -; iexact Hren
    iintro %isR Hfa -
    ispecialize Hnf $$ %isR Hfa Hlc123 %d.P %WIn %PkIn
    rw [hnf]
    iapply Hnf
  icases Hres with (⟨%Herr, %isR, %nb, %γB, %iN, %Hbe, Hnew, #HhkAt, Hoo, -, #HnFile, -⟩ | ⟨%Herr, -, -⟩)
  rotate_left
  · exfalso
    exact Herr.2.2 ⟨hsop.1 ss, hsop.2.1 _ _⟩
  subst Herr Hbe
  have hbm : (bm.at iN).tagOf = some iN := rfl
  isimp only [hbm] at Hnew
  isimp only [hnf] at Hoo
  let d' := { n0 with γB := γB, be := nb }
  have hgx' : d'.gx = gx' := rfl
  have hP' : d'.P = d.P := rfl
  have hcm' : d'.cm = true := rfl
  have hbr' : mvcc.bridgeParams d'.P := hbr
  let π' := futPhys π0 d'.γB
  ihave #HhkAtN : backend.hooksAt d'.be (storage.hooksIface hk) $$ []
  · iexact HhkAt
  (try wp_auto)
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  -- `s.consistIndex.SetBackend(newbe)`: the protocol moves to the snapshot's backend's names
  iunfold applyBackend at Hab
  icases Hab with ⟨Hown, Hmo⟩
  ihave #Hcipkg' : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  ihave Hls' : lsOwn (GF := etcdDistGF) π' $$ [Hls0]
  · iunfold lsOwn; iexact Hls0
  let RIn : IProp etcdDistGF := iprop(backend.onFs (backend.nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare iN J) ∗
    backend.inoCur γB.db (1 : Qp).half.half iN ∗ □ (∀ k : w64, ⌜uint.nat k ≤ uint.nat sv.Metadata'.Index'⌝ -∗ S.Rm k))
  ispecialize Hout $$ %iN %γB %d.P %WIn %PkIn %PkhIn %PrIn %HkIn %γ.ph %Lk %st
  have heIn : δ.withPh γ.ph = γ := hγ.symm
  isimp only [heIn] at Hout
  ispecialize Hout $$ Hinv
  wp_apply (wp_ci_installOpened hSnap (CIP γ.reg γ.dn) γ ci st s' π0 b rt s E d hkb
      γr ρ.lw k0 γil d' D hmeta rfl rfl
      ⟨by simp [s', ciEff, π', π0], by simp [s', ciEff, π', π0]⟩ (by simpa [π', π0] using hle)
      hstart rfl rfl p ρ0 ρIn (withBornWriteB γf key (S.Tk γB iN J sv.Metadata'.Index')) RIn (config.backendPathOf cfg.DataDir')
      TMin PkhIn Qo iN bm hbm hret d.be d.γB γp Htb0 hrbw hbr' hlpw hcm'
      _ _ (incomingRetire_parked p ρ0 ρIn E ρ.lw d))
    $$ [Hown Hrtm Hnew Hls' Hlast Hbo Hpin0 HwReg Hoo Hst Hout] as
      ⟨Hcur, #Hreg', Hown, Hrtm, HTk, ⟨Hnm, HinoN, #HRmF⟩, Hpin, #HshO, HrQ, Hback, Hswap, HnCk, HmB',
       #HnBS, #HnSC, HnTok, HnOk, #Hhv0, HnH, HnRB, HnRA, HnPl, HnOh, HnOB, HrtA, HrtM, #HnS, Hnwb,
       %AIn, %uIn, %gIn, #HAIn, %himgIn, #HmvIn, HsF, HinState, Hphase⟩
  · isplitr; · iExactEq Hisci; rfl
    isplitr; · iExactEq Hinv; rfl
    isplitr; · iExactEq Hend; rfl
    isplitl [Hown]; · iExactEq Hown; rfl
    isplitl [Hrtm]; · iExactEq Hrtm; rfl
    isplitl [Hnew]; · iExactEq Hnew; rfl
    isplitl [Hls']; · iExactEq Hls'; rfl
    isplitr; · iExactEq HpubIn; rfl
    isplitl [Hlast]; · iExactEq Hlast; rfl
    isplitl [Hbo]; · iExactEq Hbo; rfl
    isplitl [Hpin0]; · iExactEq Hpin0; rfl
    isplitr; · iExactEq HWP; rfl
    isplitl [HwReg]; · iExactEq HwReg; rfl
    isplitr; · iintro !>; iExactEq HkSz; rfl
    isplitl [Hoo]; · iExactEq Hoo; rfl
    isplitl [Hst]; · iExactEq Hst; rfl
    iExactEq Hout
    unfold PkIn HkIn
    rw [hγ] <;> rfl
  have hlenIn : A'.length = AIn.length := by
    have ht := himgIn.1
    rw [metaIdx_of_metaIs hmeta] at ht
    have hia := hiA
    rw [hstart] at hia
    change uint.Z sv.Metadata'.Index' = 0 + (A'.length : Int) at hia
    have := uint_nat_eq sv.Metadata'.Index'
    omega
  ihave %heA := srvRLogLb_eq_of_len γr A' AIn hlenIn $$ [$HA' $HAIn]
  subst AIn
  iunfold incomingState at HinState
  ihave #HinState := HinState
  ihave ⟨HnPl, #HnPool⟩ := bkRPool_rdPool d'.γB d'.P d'.be $$ HnPl
  ihave #HnB := backend.isBackendS_isBackend _ _ _ _ _ _ _ PrNew $$ HnBS
  iunfold backend.okCl at HnOk
  icases HnOk with ⟨HokO, #HokP⟩
  icases toks_take d'.γB.wb 6 2 (by omega) $$ Hnwb with ⟨Hnwb, Hwb2⟩
  icases toks_take d'.γB.wb 4 1 (by omega) $$ Hnwb with ⟨Hnwb, Hwb1⟩
  icases toks_take d'.γB.wb 3 2 (by omega) $$ Hnwb with ⟨Hwa2, Hwb2'⟩
  ihave #HnSup := wbSupply_of_stock E γp d' $$ [$HWP $HnS]
  ihave #HkSz' : □ (∀ (γ' : backend.BNames) (b' : Loc), mvcc.keySized (GF := etcdDistGF) γ' d'.P b') $$ []
  · rw [hP']; iexact HkSz
  -- the old backend's objects, from the rest resource
  obtain ⟨secured, hRO, -⟩ := hRO
  rw [hRO]
  iunfold srvRestOwnAtH at HRS
  icases HRS with ⟨HoRO, HoObj⟩
  iunfold srvRestOwnAt at HoRO
  -- (P6.2) the old backend's buckets: nothing uses them after the install
  icases HoRO with ⟨-, -, ⟨HoMem, HoVt⟩, -⟩
  iunfold srvObjsOn at HoObj
  icases HoObj with ⟨HoAl, HoAu, HoLe, HoCl⟩
  ihave #HsrvW := Hsrv
  iunfold isServerM at HsrvW
  icases HsrvW with ⟨-, -, -, ⟨%vW, HfW⟩, -⟩
  iunfold srvFieldsAtM at HfW
  icases HfW with ⟨-, -, -, -, -, %HenvW, -⟩
  have hwin : E.win = none := HenvW.2.2.1.1
  have hstq : E.stq = (1 : Qp).half.half.half := HenvW.2.2.1.2.1
  imod incomingReleaseKV hj s γ π' E γr ρ.lw ua x d L0 Lr hkb hwin hstq hns
      $$ [$HkvAll $Hufor $HaKV $HshO $HrQ $HL0] with
        ⟨#Haus, HmO, HmB, HwSt, HcrO, HERD, HLt1, HLt2,
         ⟨%up, %Hup, HuOwn⟩, ⟨%Ll, %HLeq, #HlK, HlUser, Hdom⟩, %γtw, %HWt, #Hti, HlWt⟩
  iunfold lease.lessorUserW at HlUser
  icases HlUser with ⟨HlOwn, HlRd, HlRv⟩
  -- the store invariant and the store's handle (`isServer`'s `srvKVInvsOff`)
  ihave #Hsrv3 := Hsrv
  iunfold isServerM at Hsrv3
  icases Hsrv3 with ⟨-, -, -, -, #Hat3, -⟩
  iunfold srvAtomicsM at Hat3
  icases Hat3 with ⟨-, -, #Hkvi⟩
  ihave ⟨#HkS, %Hkm⟩ := srvKVInvsM_kvStoreInvW s E γr $$ Hkvi
  rw [Hkm.1, Hkm.2]
  ihave #HkS' := HkS
  iunfold srvApi.kvStoreInvG at HkS'
  icases HkS' with ⟨#HisM, -⟩
  (try wp_auto)
  -- "restoring lease store", then (lease-fix7) the demotion, (lease-fix6) the claim loaded, then
  -- `s.lessor.Recover(newbe, …)`
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  -- (lease timing S5 stage B, 2026-12-06) `s.loadLeaseClaim(newbe)` (lease-fix6, 2026-12-08: before the lessor's `Recover`, which it
  -- followed until then): the claim the new backend holds
  -- its read through the new backend's shared read transaction (`bk_metaReadTxAnyX`), on the meta
  -- reader's token (`HrtM`, lent and given back); the claim fields and the lessor from the server's
  ihave #HbkpkgC : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #HschpkgC : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #HnBC : backend.isBackend (GF := etcdDistGF) d'.γB d'.P (mvcc.api.mvccW d'.gx)
      (PkIn d'.γB) d'.be PrNew $$ []
  · iExactEq HnB; rfl
  ihave #HhvC : backend.hvV (GF := etcdDistGF) d'.γB true $$ []
  · iExactEq Hhv0; rw [hP', backend.hvWInit_of_wf (KBReal_hvWfD_of_metaIs d hmeta hcl.2)]
  have hciC : ciKeys d'.P := by rw [hP']; exact hP.2.2.1
  ihave #HsrvC := Hsrv
  iunfold isServerM at HsrvC
  icases HsrvC with ⟨-, -, -, ⟨%vC, HfC⟩, -, -⟩
  iunfold srvFieldsAtM at HfC
  icases HfC with ⟨-, -, -, -, -, -, -, #HlvC, #HlokC, -, -, -, -, -, -, -, -, -, -, -, -, -, #HlciC⟩
  ihave %HlvEq := typedPointsto_agree_wand _ _ _ _ _ $$ HlvC Hlpf
  ihave #HlokL : lessorOk (GF := etcdDistGF) ρ.kv E.lg ρ.kv.au (lease.lessorIface lp) $$ []
  · first | (rw [← HlvEq]; iexact HlokC) | (rw [HlvEq]; iexact HlokC)
  iclear HlvC
  iclear HlokC
  -- (lease-fix7, 2026-12-08) `s.leaseDemote()`: every restore demotes the lessor first (its claim `0`), then
  -- loads the image's claim
  -- (#90 r36, ledger 2026-12-09 r36) with the apply thread's half of the lessor's epoch (`E.LE`, the server's
  -- `srvLessorEpoch`, `srvEnvOk`'s `srvLpFix`), lent: the epoch ends (`epochEnded`), what `Recover` takes
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hfixE⟩ := HenvW.2.2.2
  ihave Hle : srvLessorEpochAt (GF := etcdDistGF) (srvRowOf E.lpRow) s ρ.kv (mvcc.api.mvccLeases E.γ) cw $$ [Hle]
  · rw [← hfixE.le]; iexact Hle
  iunfold srvLessorEpochAt at Hle
  icases Hle with ⟨%lE, %εE, #HlE, HepE, #HpoolE, %HεE, HrvE⟩
  ihave %HlEq := typedPointsto_agree_wand _ _ _ _ _ $$ HlE Hlpf
  subst HlEq
  ihave HepE : lessorEpochO ρ.kv (lease.lessorIface lp) (some (mvcc.api.mvccLeases E.γ, εE)) $$ [HepE]
  · iExactEq HepE; rfl
  wp_apply (hLD s ρ.kv E.γcl E.lg ρ.kv.au (lease.lessorIface lp) (some (mvcc.api.mvccLeases E.γ, εE))) $$ [HepE]
    as ⟨HepE, HendE⟩
  · iframe HlciC Hlpf HlokL HepE
  ihave #HeeE : lease.epochEnded (GF := etcdDistGF) (mvcc.api.mvccLeases E.γ) εE $$ [HendE]
  · iapply HendE; ipureintro; rfl
  ihave HepE : lessorEpoch (GF := etcdDistGF) ρ.kv (lease.lessorIface lp) (mvcc.api.mvccLeases E.γ) εE $$ [HepE]
  · iExactEq HepE; rfl
  iunfold lessorEpoch at HepE
  icases HepE with ⟨%lpE, %HlpE, #HinvE, HehE, #HpinsE⟩
  (try wp_auto)
  -- (the claim tie's ghost) the claim loaded is the claim of the image's log `A'` (its stored index, `hmeta`, `hiA`)
  ihave #HokPC : backend.okOpen (GF := etcdDistGF) d'.γB 0 (backend.okData d'.P D) $$ []
  · rw [hP']; iexact HokP
  -- (#90 r47, ledger 2026-12-09 r47) the claim only moves forward: the image's claim is at least the apply thread's
  -- (`cw`, the claim of the applied log `A`, a prefix of the image's `A'`: the snapshot's index is at least the applied
  -- one, and the claim grows along the log without wrapping), so the epoch, at most `cw`, is at most the image's claim.
  -- (#90 r48) `cw = srvClaimM γr A` (`hcwA`), `A <+: A'` (`hAA'`), `A'` shorter than `2^64` (`hiA`):
  -- `kvClaim_mono_prefix`.
  have hcw : uint.nat cw ≤ uint.nat (srvClaimM γr A') := by
    have hlen : A'.length < 2 ^ 64 := by
      have hb : uint.Z sv.Metadata'.Index' < 2 ^ 64 := by word
      have h0 : 0 ≤ uint.Z γr.raft.ai0 := by word
      omega
    have := kvClaim_mono_prefix γr.kv A A' hAA' hlen
    rw [hcwA]; unfold srvClaimM; word
  -- (#90 S7b, pg36, ledger 2026-12-11 pg35 (B)) the install's case of `loadLeaseClaim`: the thread's `¼`, T3′'s floor
  -- raised inside the applied index's invariant (the server's, `srvAtomicsM`) to the image's claim, at least `cw`
  ihave #HsrvA := Hsrv
  iunfold isServerM at HsrvA
  icases HsrvA with ⟨-, -, -, -, #HatA, -⟩
  iunfold srvAtomicsM at HatA
  icases HatA with ⟨#HainvW, -, -⟩
  ihave #HpLLC : ⌜E.γcl = E.γcl ∧ uint.Z cw ≤ uint.Z (srvClaimM γr A')⌝ $$ []
  · ipureintro; exact ⟨rfl, by word⟩
  wp_apply (hLLC (some E) s _ E.γcl _ _ _ _ iprop(mvcc.bkRTx d'.γB d'.P d'.be ∗ backend.okOwn d'.γB 0) _ γr A'
      (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) hcl.1)
      $$ [HrtM HokO Hclh] as ⟨⟨HrtM, HokO⟩, Hclh⟩
  · dsimp only
    iframe HlciC Hlpf HlokL Hclh HainvW HpLLC
    isplitl [HrtM HokO]
    · iframe HokO; iunfold mvcc.bkRTx; iunfold apply.bkRT at HrtM; iExactEq HrtM; rfl
    iintro !> %Φ' !> - HΦ'
    wp_apply (hRTx d'.γB d'.P _ _ PrNew d'.be) $$ [$HnBC] as %rt #Hrtf
    iapply HΦ'
    iapply (bk_claimReadTxV hrRL hrRU hrUR hID hName hSafe d' hciC _ _ d'.be rt D PrNew)
    iframe HbkpkgC HschpkgC HnBC Hrtf HokPC
  ihave Hclh : dghostVar (GF := etcdDistGF) E.γcl (DFrac.own (1 : Qp).half.half) (srvClaimM γr A') $$ [Hclh]
  · iexact Hclh
  ihave HrtM : apply.bkRT (GF := etcdDistGF) d' $$ [HrtM]
  · iunfold apply.bkRT; iunfold mvcc.bkRTx at HrtM; iExactEq HrtM; rfl
  (try wp_auto)
  -- `s.lessor.Recover(newbe, …)`: the lessor on the new backend, no lease live
  ihave #Hlspkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  -- (the lease-expiry plan's S1) the range deleter's owner's half, for `Recover` to replace
  -- (the mvcc merge) `Hrdat` is `∃ rd, lease.rdOwn (mvccLeases E.γ) rd ∗ mvccDeleter rd E.γ`
  icases Hrdat with ⟨%rd0, Hro, -⟩
  have hmonoL : mono = true → ∀ id ∈ Ll, id ∈ recs.map (·.1) := by
    intro hm
    cases hl : E.lg
    · rw [(hlgf hl).2] at hm; cases hm
    · rw [HLeq hl]; exact hrmono hm
  imod ever_live_modeM E lp mono U Ll _ hmlg $$ [Hlinv Hlrev HEv0 HlOwn] with ⟨HEv0, HlOwn, %HUm⟩
  · iframe Hlinv Hlrev HEv0 HlOwn
  have hUL0 : mono = true → ∀ u ∈ U, u ∈ L0 := fun hm u hu => by
    rw [← HLeq (hmlg hm)]; exact HUm hm u hu
  ihave #HRqs := HRqs $$ %hUL0
  have hULL : ∀ id ∈ recs.map (·.1), id ∈ U → id ∈ Ll := by
    intro id hid hu
    cases hm : mono
    · cases hl : E.lg
      · rw [(hlgf hl).1] at hid; cases hid
      · rw [HLeq hl]; exact hrUL hm id hid hu
    · exact HUm hm id hu
  -- the ids the lessor ever had: handed over with a record (in a cluster that grants leases), kept
  -- otherwise
  ihave ⟨HEvR, HEvK⟩ : iprop((if recs = [] then iprop(True) else lease.leaseEver (mvccLeases E.γ) U) ∗
      (if recs = [] then apply.everOwn E U else iprop(True))) $$ [HEv0]
  · by_cases hrn : recs = []
    · rw [if_pos hrn, if_pos hrn]; iframe HEv0
    · rw [if_neg hrn, if_neg hrn]
      cases hl : E.lg
      · exact absurd (hlgf hl).1 hrn
      · isplitl
        · iapply apply.everOwn_of_lg E U hl $$ HEv0
        · itrivial
  -- (#90 pg66, S8c's (B), ledger pg65 (R1)) the records' TTL records, from the server's TTL pin (`srvWPins`'s) and
  -- `srvWlt` of each record at the cluster's minimum, the lessor's cell's
  ihave #HpinsE2 := HpinsE
  icases HpinsE2 with ⟨-, #HtpE, -⟩
  ihave #HTtlR : □ (∀ (id tr : w64), ⌜(id, tr) ∈ recs.map (fun x => (x.1, x.2.1))⌝ -∗ ∀ mt : w64,
      lease.lF go!"minLeaseTTL" lp ↦□ mt -∗
      lease.ttlRec (mvccLeases E.γ) id (sint.Z (lease.grantTTL mt tr))) $$ []
  · iintro !> %id %tr %hm %mt #Hc
    ihave %Hmt := typedPointsto_agree_wand _ _ _ _ _ $$ Hc HlMtW
    subst Hmt
    iapply lease.ttlRec_of_pin (mvccLeases E.γ) (srvWlt ρ.kv)
    isplitl []
    · iexact HtpE
    · imodintro; iapply HWltR $$ %(mvccLeases E.γ) %id %tr %hm
  ihave HU0 := srvPrI_rbUpdS_lease (GF := etcdDistGF) γr k0 π0.ls (fun _ => True) (backend.rbData d.P D) trivial
  icases srvTag_replace E γr A A' Ll Lr hAA' ht $$ [Htag HA' Hdom HlRv] with ⟨%Dtag,HlRv,HbackTag⟩
  · iframe Htag HA' Hdom HlRv
  wp_apply hLR Dtag lp (mvccLeases E.γ) d.be d' (mvcc.api.mvccW d'.gx)
      (PkIn d'.γB) (1 : Qp).half
      (fun _ => True) (backend.rbData d.P D) _ rd0 Ll _ mono recs U reqOf Lr εE PrNew
      trivial (by rw [hP']; exact hlpw) hbe0 hmonoL hULL hreq hperm hrem hcap
    $$ [$HU0 HoLe HlOwn HlRv HnOh Hwb2 HnRB Hro HEvR HehE]
    as ⟨HnLe, HlOwn, HEvP, #HRq', HlRv, Hro, HnOh, HehE, HnRB, -⟩
  · -- (2026-11-02, the backend-auth-split stage) at every bucket (`rbOwn` is `rbPart ⊤`): the
    -- lessor, first on the new backend, gives its tracked buckets idle (`rbOwnIn ⊤`)
    ihave HnRB := backend.rbOwnIn_part (GF := etcdDistGF) _ _ _ $$ HnRB
    isimp only [hP'] at HnRB
    rw [hP']; iframe #; iframe HoLe HlOwn HlRv HnOh Hwb2 HnRB Hro HEvR HehE
  ihave ⟨HlRv,Hdom,Htag⟩ := HbackTag $$ HlRv
  -- (#90 r36) the epoch half back into `E.LE`
  ihave Hle : E.LE (srvClaimM γr A') $$ [HehE HrvE]
  · rw [hfixE.le]
    iunfold srvLessorEpochAt
    iexists lease.lessorIface lp, εE
    iframe Hlpf HpoolE
    isplitl [HehE]
    · iunfold lessorEpoch
      iexists lpE
      iframe HinvE HehE HpinsE
      ipureintro; exact HlpE
    isplitr
    · ipureintro; omega
    -- (S5c of the promise ghost, ledger 2026-12-10 pg19) the epoch ended (`Demote`'s), the row kept (its floor at most
    -- the old claim, at most the image's)
    iintro %hlm
    ihave ⟨-, %mid, %γa, %f0, #Hm, Hr, %hf⟩ := HrvE $$ %hlm
    isplitl []
    · ileft; iexact HeeE
    iexists mid, γa, f0
    iframe Hm Hr
    ipureintro; omega
  ipersist s
  ihave HnRB : backend.rbOwnIn d'.γB (fun _ => True)
      ((backend.rbData d.P D).insert go!"lease" (((backend.rbData d.P D).lookup go!"lease").getD ∅))
      $$ [HnRB]
  · have hlk : ((backend.rbData d.P D).lookup go!"lease").getD ∅ =
        (Option.filter (fun _ => true) (D.lookup go!"lease")).getD ∅ := by
      rw [rbData_real_lookup d D go!"lease" (by decide)]
      cases D.lookup go!"lease" <;> rfl
    rw [hlk]
    iexact HnRB
  -- the image's lease bucket, kept (opaque from here: the later calls' posts would unfold it)
  generalize hlb : (((backend.rbData d.P D).lookup go!"lease").getD ∅) = lb
  -- Recover returns the raw lease bucket after its last initialization write.
  -- Keep the client share for the applier and finish MVCC registration.
  imod srvLeaseProtect d'.γB ((backend.rbData d.P D).insert go!"lease" lb)
    (by simp [mvcc.leaseName, go_etcd_io.etcd.server.v3.storage.schema.leaseName])
    $$ HnRB with ⟨#Hprot, Hlease, HnRB⟩
  imod HsF $$ [$Hprot $HrtA $HrtM] with ⟨#Hstamp, HsF, HrtA, HrtM⟩
  ihave ⟨HsF, #HdfKeys, -⟩ := srvDf_openKeys d' (PkIn d'.γB) (kvModel γr.kv A') (crevOf γr.kv A') uIn D $$ [HsF]
  · iExactEq HsF; rfl
  ihave HEv : apply.everOwn E (U ++ recs.map (·.1)) $$ [HEvP HEvK]
  · by_cases hrn : recs = []
    · irevert HEvK
      simp only [if_pos hrn]
      rw [hrn, List.map_nil, List.append_nil]
      iintro H; iexact H
    · irevert HEvP; simp only [if_neg hrn]; iintro H
      cases hl : E.lg
      · exact absurd (hlgf hl).1 hrn
      · iapply apply.everOwn_to_lg _ _ hl $$ H
  -- the new range deleter, `s.kv.Write(traceutil.TODO())` (R4, 2026-11-07): `mvccDeleter` of the
  -- closure, from `KV.Write.contract` at the store handle's dynamic type (`shapes.law`) and `hTODO`
  -- (`lean`'s `lease.rdAt_intro` over `watchableStore.Write.spec`, until then)
  ihave Hrdat : iprop(∃ rd : GoFunc, lease.rdOwn (mvccLeases E.γ) rd ∗ mvcc.api.mvccDeleter rd E.γ) $$ [Hro]
  · haveI := Hp.1
    ihave %Hshd := hsh.1 E.kv E.γ $$ HisM
    obtain ⟨dty, dv, Hdeq, -, hWrC, -⟩ := Hshd
    ihave #HisMd : mvcc.api.isMvcc (interface.mkOk dty dv) E.γ $$ []
    · rw [← Hdeq]; iexact HisM
    iexists _
    iframe Hro
    iunfold mvcc.api.mvccDeleter
    isplitr
    · ipureintro; intro h; injection h with _ _ h3; cases h3
    iintro !> %q %B %Pw %Pre %Q %fw %R %Φ' !> ⟨Hmrd, HmBd, #Hhkd, Hpre, Hrund, HAUd⟩ HΦ'
    ihave #Htpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.pkg.v3.traceutil $$ []
    · iPkgInit
    ihave #Hmpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
    · iPkgInit
    rw [Hdeq]
    wp_auto
    wp_apply hTODO as %tr ⟨%Htrnn, Htr⟩
    (try wp_auto)
    wp_apply (hWrC E.γ tr true q B Pw Pre Q fw R)
      $$ [Hmrd Htr HmBd Hpre Hrund HAUd] as %tw ⟨-, HmBd, Htw, HQ⟩
    · iframe #; iframe Hmrd Htr HmBd Hpre Hrund HAUd
      ipureintro; exact Htrnn
    (try wp_auto)
    iapply HΦ'
    iframe HmBd HQ
    icases Htw with ⟨%σw, Htw, HR⟩
    iexists tr, σw
    iframe Htw HR
  (try wp_auto)
  -- `s.kv.Restore(newbe)`: the store over the image's history at the new backend
  -- (`KV.Restore.contract` at the store handle's dynamic type, at `restoreArgs_holds`'s
  -- precondition: no hook yet, no lease live)
  wp_apply hInfo $$ []
  · iexact Hlgz
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  ihave #Hmvpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
  · iPkgInit
  -- (R4, 2026-11-07; auth-lease S3a §5) `KV.Restore`'s pending items are the image's leased keys
  -- (`hnl`: each lease among `Recover`'s live set `Lr`), each short (the log's puts', `Hkey`): its
  -- `leaseOwn` at `Lr` and those items; the model by the mode
  imod (srvKVInvsM_keysA s E γr A') $$ Hkvi HA' with %Hkey
  have hpi : mvcc.pendItems (kvModel γr.kv A') [] =
      mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γr.kv A')) := mvcc.api.pendItems_nil _
  have hit : ∀ it lid, (mvcc.pendItems (srvApi.stAt (kvModel γr.kv A')
      (crevOf γr.kv A')).log []).lookup it = some lid →
      lid ∈ Lr ∧ (it.Key'.length : Int) < 2 ^ 63 - 1 := by
    intro it lid h
    rw [srvApi.stAt_log, hpi] at h
    refine ⟨hnl it.Key' lid h, ?_⟩
    have h' : ((mvcc.findKey it.Key' (mvcc.stateAfter (kvModel γr.kv A'))).bind
        mvcc.kvLease) = some lid := h
    cases hf : mvcc.findKey it.Key' (mvcc.stateAfter (kvModel γr.kv A')) with
    | none => rw [hf] at h'; cases h'
    | some kv =>
      have hk : kv.key = it.Key' := by unfold mvcc.findKey at hf; simpa using List.find?_some hf
      have hl := mvcc.stateAfter_keys Hkey.1 kv (List.mem_of_find?_eq_some hf)
      rw [hk] at hl
      unfold etcdKeyMax at hl
      omega
  have hlA : x.log <+: kvModel γr.kv A' := by
    rw [hxA.1]; exact kvModel_prefix γr.kv A A' hAA'
  have hcA : x.crev ≤ crevOf γr.kv A' := by rw [hxA.2]; exact crevOf_mono γr.kv A A' hAA'
  ihave #Hnx : srvApi.kvNx (GF := etcdDistGF) γr (kvModel γr.kv A') $$ []
  · iunfold srvApi.kvNx; iexists A'; iframe HA'; ipureintro; exact ⟨rfl, Hkey⟩
  haveI := Hp.1
  ihave %Hsh := hsh.1 E.kv E.γ $$ HisM
  obtain ⟨kty, kvv, Hkveq, -, -, -, -, -, -, -, -, -, hRestC, -⟩ := Hsh
  ihave #HisM' : mvcc.api.isMvcc (interface.mkOk kty kvv) E.γ $$ []
  · rw [← Hkveq]; iexact HisM
  rw [Hkveq]

  have hnIn : uint.nat st.p ≤ uint.nat s'.p := by unfold s'; word
  ihave #HiNew : inv applyN (consInv (GF := etcdDistGF) (γ.withPh π') TRow.triv Lk) $$ []
  · iExactEq Hinv; rfl
  ihave HkInKV : srvApi.kvStoreInvG (GF := etcdDistGF) (interface.mkOk kty kvv) E.γ
      (srvApi.kvNx γr) (srvApi.crevOk γr) E.γs $$ []
  · rw [← Hkveq]; iExactEq HkS; rfl
  wp_apply wp_incomingRestoreGuarded Hp gIn γ π0 d' D E γr A' ρ.lw s' s ρIn kty kvv
      (clusterNoSnap γr.raft.raft.cl → E.lg = false) γtw x.log x.crev st p k0 γil
      hnIn rfl hiA himgIn.2.2 hlA hcA d (E.Pk d) (PkIn d'.γB) uIn Lr hst.1 hit iprop(lendRead ρ.lw false ∗ unbumpWit ρ.lw)
    $$ [HkInKV Hphase Hswap Hback Hpin Hcur HwSt HcrO HlWt HCp HmO HmB HsF HnH HlOwn]
    as ⟨HmO, HmB, HoRest, HnH, HlOwn, HwSt, HlWt, Hst, HcrO, Hbo, HlendReturn, HtimerOwn, #Htimer⟩
  · iunfold incomingState
    iframe HinState Hphase Hswap Hback Hpin Hcur HiNew HA' HkInKV Hti HwSt HcrO HlWt Hnx
    iframe HCp HmO HmB
    isplitl [HsF]; · iExactEq HsF; rfl
    iframe HnH HlOwn
  isimp only [hpi] at HlOwn
  ihave HlWt : E.Wt none $$ [HlWt]
  · rw [HWt]; iexact HlWt
  ihave HwSt : srvApi.wStQ E.γs E.stq (kvModel γr.kv A') (crevOf γr.kv A') $$ [HwSt]
  · rw [hstq]; iexact HwSt
  (try wp_auto)
  ihave #HCI' : isServerCI (GF := etcdDistGF) s (γ.withPh π') ci γr.raft.raft.cl TRow.triv Lk CIP $$ []
  · iunfold isServerCI
    isplitr; · iexact Hcif
    isplitr; · iExactEq Hisci; rfl
    isplitr; · iexact HiNew
    iExactEq Hend; rfl
  let TMhook := TMn π' d'.γB d.P iprop(True) (fun _ => iprop(True))
  wp_apply wp_compactionPostLock_mode fresh gBoot (1 : Qp).half.half s (γ.withPh π') ci
      γr.raft.raft.cl TMhook γr ρ.lw k0 γil
      (incomingTM_access fresh γr.raft.raft.cl tagIn ρ.lw IrIn QIn (γ.withPh π') d'.γB d.P
        iprop(True) (fun _ => iprop(True)))
      $$ [HCI'] as %g ⟨%Hgnn, #HhkS⟩
  · iExactEq HCI'; rfl
  wp_apply hSTP d'.γB d'.P (mvcc.api.mvccW d'.gx) (PkIn d'.γB) PrNew d'.be
      (1 : Qp).half func.nil g $$ [HnOh HnH Hwb1] as ⟨HnOh, HnH⟩
  · iframe HnBC HnOh HnH
    iunfold backend.wbTok; iexact Hwb1
  (try wp_auto)
  ihave Hab' : applyBackend (GF := etcdDistGF) (γ.withPh π') ci (srvBeIface d'.be) $$ [Hown HmB']
  · iunfold applyBackend
    isplitl [Hown]; · iExactEq Hown; rfl
    iapply (applyMeta_of_at (γ.withPh π') d'.γB d'.P d'.be _ rfl rfl rfl rfl) $$ HmB'
  wp_apply (wp_ci_getQ (Rw := TRow.triv) hCIg (CIP γ.reg γ.dn) (γ.withPh π') (1 : Qp).half.half
      ci (srvBeIface d'.be) rt s' rfl Lk (crMoveK (γ.withPh π') ρ.lw γr k0 γil))
      $$ [Hst Hab' Hrtm] as ⟨Hst, Hab', Hrtm⟩
  · isplitr; · iExactEq Hisci; rfl
    isplitr; · iexact HiNew
    isplitl [Hst]; · iExactEq Hst; rfl
    isplitl [Hab']; · iexact Hab'
    isplitl [Hrtm]; · iExactEq Hrtm; rfl
    iright; imodintro
    iapply (incomingCIP_reload fresh gBoot ρ.lw γr.raft.raft.cl γ.reg γ.dn sv.Metadata'.Index' tI rt hrt γr E)
    isplitr; · imodintro; iexact HcpI
    iframe HrtC HpubIn
  wp_apply hU64 as %fl5 -
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [fl5]
  isplitr
  · ipureintro; rfl
  iintro %fsl5 ⟨-, -⟩
  (try wp_auto)
  wp_apply (lc := 2) hInfo $$ []
  · iexact Hlgz
  isimp only [hP'] at HnTok
  ihave HnTok := (backend.rbClaimToks_set d'.γB d.P (fun _ => True)
    (fun n => membership.memberBkts n ∨ ¬ membership.memberBkts n)
    (fun n => ⟨fun _ => Classical.em _, fun _ => trivial⟩)).1 $$ HnTok
  icases (backend.rbClaimToks_split d'.γB d.P membership.memberBkts (fun n => ¬ membership.memberBkts n)
    (fun _ h1 h2 => h2 h1)).1 $$ HnTok with ⟨HnTokM, HnTok⟩
  imod backend.rbClaimToks_noClaim d'.γB d.P membership.memberBkts _ $$ HnTokM with #HnNC
  ihave #HnRO : srvBeRO (GF := etcdDistGF) d' $$ []
  · iunfold srvBeRO; iexists d'.gx, (PkIn d'.γB), PrNew
    isplitr; · iexact HnBC
    isplitr; · iexact HhvC
    isplitr; · iExactEq HnPool; rfl
    isplitr; · iExactEq HnNC; rfl
    isplitr; · ipureintro; exact ⟨hmbP.1, hmbP.2.1⟩
    ipureintro; exact hciC
  ihave HnBP : backend.bPathQ (GF := etcdDistGF) d'.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J $$ [Hnm HinoN]
  · iapply Robust.dataBPathQ
    iframe Hnm HinoN
  ihave ⟨%mdNew, %hmdNew, #HmetaDf⟩ := srvDf_openMode d' (config.backendPathOf cfg.DataDir') iN
    d'.gx (PkIn d'.γB) (PkhIn d'.γB) iprop(True) PrNew (HkIn d'.γB)
    $$ [HnBS HnSC HdfKeys HnFile HnPool]
  · isplitr; · iExactEq HnBS; rfl
    isplitr; · iExactEq HnSC; rfl
    isplitr; · iExactEq HdfKeys; rfl
    isplitr; · iExactEq HnFile; rfl
    iExactEq HnPool; rfl
  ihave #HdfNew : srvBeDf (GF := etcdDistGF) d' (config.backendPathOf cfg.DataDir') true $$ []
  · simp only [srvBeDf, ↓reduceIte]
    iexists mdNew; iframe HmetaDf; ipureintro; rw [hmdNew]; rfl
  ihave #HnsDf := HnFile
  iunfold backend.bFile at HnsDf
  icases HnsDf with ⟨-, %hnsDf⟩
  iapply (wp_notCrashed_acc _ _ rfl)
  iintro HncDf
  imod incomingEnd Tn Permit s cfg.DataDir' J E ρ.lw d key γf γp d'
    (S.Tk d'.γB iN J sv.Metadata'.Index') hkb
    (fun k hk => hget d'.γB iN J sv.Metadata'.Index' k hk (by rw [hSdd]; exact hnsDf.1))
    $$ [HheldDf Hbo HTk HnBP HrtM HnOB Hlc1 Hlc2] HncDf
    with ⟨HncDf, HTk, HnBP, Hbefull, ⟨%d2, %Hd2, HoMon⟩, HoAT, #HoRO, HoPl, HoOB, HlvF, Hlh, Hub, Hbeback⟩
  · icases Hbo with ⟨Hl, Hu⟩
    iframe HheldDf Hl Hu HnBP HdfNew HWP HnRO HnS HrtM HnOB Hlc1 Hlc2
    iExactEq HTk; rfl
  imodintro; isplitl [HncDf]; · iexact HncDf
  (try wp_auto)
  icases Hbeback $$ Hbefull with ⟨Hbm, HbeA, HγbeA⟩
  wp_apply sync.RWMutex.wp_Unlock $$ [$Hbl Hbm] as Hbr
  · iframe #; inext; iexact Hbm
  (try wp_auto)
  -- `s.r.storage.Release(snapshot)`: the snapshot's index taken, the older files released
  icombine Hstpf Hst0 gives %Hsteq
  have Hsteq' : st0 = interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.storage.ty) #stp := by
    first | exact Hsteq.symm | exact Hsteq.2.symm
  subst Hsteq'
  icases Hsws with ⟨%hd, #Hsws'⟩
  ihave %Hss := isWalStorage_ss_agree (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.storage.ty) #stp) hd γw.wal.h ss γw.ss $$ [Hsws' Hsave]
  · iframe Hsws' Hsave
  subst Hss
  ihave %Hsok := isWalStorage_ok _ _ _ $$ Hsave
  obtain ⟨si, Hsieq⟩ := Hsok
  ihave HRAU := rnDurK_read_au γw.node γw.id γw.walK γw.wal.h $$ Hdur Hwap
  ihave #HRel := walRelease_spec _ γw.wal.h γw.ss _ Hsieq q sn smp DFrac.discard DFrac.discard
      sv.Metadata' (config.snapDirOf cfg.DataDir') S.γsd S.img S.Rm iw mw (token γw.wal.app) Hmw $$ Hsave
  have Hsieq0 := Hsieq
  simp only [interface.mkOk, GoInterface.ok.injEq] at Hsieq
  subst Hsieq
  wp_apply HRel $$ [Hwo Hrdw HRAU] as %rerr ⟨Hwo, Hrdw, -, -, Hwap, %Hrerr⟩
  · iframe Hwo Hrdw HRAU Hwrec; iframe #
    iintro !> %j %hj
    ihave HRj := HRmF $$ %j []
    · ipureintro; word
    iExactEq HRj; rfl
  have hrerr : rerr = GoInterface.nil := by
    rcases Hrerr with h | h
    · exact h
    · exact absurd (hsop.1 γw.ss) h
  subst hrerr
  ihave HwT : rnWalTokA γw (srvRAddr s) q Own Cb (floorNz γf) $$ [Hwo Hwap Hrdw]
  · iunfold rnWalTokA; iexists _; iframe Hst0 Hwo Hwap Hdur Hrdw Hsave Hsdo Hcb HbcA Hhn; ipureintro; exact Hsdo1
  (try wp_auto)
  -- `s.alarmStore.Recover(schema.NewAlarmBackend(lg, newbe))`: the alarm store on the new backend
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  wp_apply hNAB as %ab ⟨%abl, %Habl, #Hablg, #Hablb, %Hablnn⟩
  subst Habl
  ihave #Halpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm $$ []
  · iPkgInit
  icases toks_take d'.γB.wb 2 1 (by omega) $$ Hwb2' with ⟨Hwb2', Hwba⟩
  ihave HnRB := backend.rbOwnIn_part (GF := etcdDistGF) _ (fun n => n ≠ mvcc.leaseName) _ $$ HnRB
  -- Split the alarm, auth and cluster claims before the three recovery calls.
  ihave HnTok := backend.rbClaimToks_sub d'.γB d.P (fun n => ¬ membership.memberBkts n)
    (fun n => (n = go!"alarm" ∨ authBkts n) ∨ n = go!"cluster") (fun n h => by
        simp only [authBkts, auth.authBkts, membership.memberBkts] at h ⊢
        rcases h with (rfl | rfl | rfl | rfl) | rfl <;> decide) $$ HnTok
  icases (backend.rbClaimToks_split d'.γB d.P (fun n => n = go!"alarm" ∨ authBkts n) (· = go!"cluster")
      (fun n h1 h2 => by
        simp only [authBkts, auth.authBkts] at h1
        subst h2
        rcases h1 with h1 | h1 | h1 | h1 <;> revert h1 <;> decide)).1
    $$ HnTok with ⟨HnTok, HnTokC⟩
  icases (backend.rbClaimToks_split d'.γB d.P (· = go!"alarm") authBkts (fun n h1 h2 => by
      subst h1; simp [authBkts, auth.authBkts] at h2)).1 $$ HnTok with ⟨HnTokA, HnTok⟩
  let PrClose := srvPrI (GF := etcdDistGF) γr k0 π0.ls
  let TMclose := incomingTM (GF := etcdDistGF) fresh γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index'))
    ρ.lw (fun _ => iprop(True)) (fun _ _ => iprop(True))
  let PkClose := incomingPk γ π0 d.P TMclose d'.γB
  isimp only [hP'] at HnPl
  ihave HoAl := alarmEmpty_beOn al d.be $$ HoAl
  wp_apply v3alarm.AlarmStore.wp_RecoverPr al d.be abl sfv.lg d'.be d'.γB d.P
      (mvcc.api.mvccW d'.gx) PkClose (1 : Qp).half
      (fun n => n ≠ mvcc.leaseName) ((backend.rbData d.P D).insert go!"lease" lb) [] PrClose (· = []) (by decide)
      (by simp [mvcc.KBReal.P, mvcc.restBuckets]) halbi.1 rfl
    $$ [HoAl HnOh Hwba Hwa2 HnRB HnPl HthT HnTokA]
    as %aerr ⟨%Haerr, HnAl, HnOh, HnPl, HthT, HnRB, -⟩
  · iframe #; iframe HoAl HnOh HnRB HnPl HthT HnTokA
    isplitr
    · ipureintro; exact Hlgnn
    isplitr
    · ipureintro; exact Hablnn
    isplitr; · iExactEq HnBC; rfl
    isplitl [Hwba]
    · iunfold backend.wbTok; iexact Hwba
    isplitl [Hwa2]
    · iunfold backend.wbTok; iexact Hwa2
    isplitr
    · ipureintro
      rw [GMap.lookup_insert_ne _ _ (by decide)]
      exact ⟨halarm, List.nodup_nil⟩
    iapply srvPrI_rbUpdS_alarm γr k0 π0.ls (fun n => n ≠ mvcc.leaseName)
      ((backend.rbData d.P D).insert go!"lease" lb) (by decide)
      (by rw [GMap.lookup_insert_ne _ _ (by decide)]; exact halarm)
  rw [alarmBk_nil]
  ihave HnAl : alarmEmpty al d'.be $$ [HnAl]
  · iunfold alarmEmpty; iexact HnAl
  subst Haerr
  (try wp_auto)
  -- `s.authStore.Recover(schema.NewAuthBackend(lg, newbe))`
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  wp_apply hNAuB as %aub ⟨%aubl, %Haubl, #Haublg, #Haublb⟩
  subst Haubl
  ihave #Habl : ablOn (GF := etcdDistGF) aubl d'.be sfv.lg $$ []
  · iunfold ablOn; iframe Haublb Haublg
  ihave #Hapkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  imod (backend.plHook_persist (GF := etcdDistGF) d'.γB g) $$ HnH with #HplRO
  let ChOld := {srvApi.srvChan (GF := etcdDistGF) γ ρ.lw with loan := true}
  let K := fun n => kitSet E.authMode n ∧ n ≠ mvcc.leaseName
  have hsplit (r : backend.Data) :
      backend.rbOwnIn (GF := etcdDistGF) d'.γB (fun n => n ≠ mvcc.leaseName) r ⊢
        backend.rbOwnIn d'.γB auth.authBkts r ∗ backend.rbOwnIn d'.γB K r := by
    unfold K
    cases hM : E.authMode with
    | any => exact absurd hM hany
    | offN γo => simp [hM, auth.AuthMode.isOn] at hon
    | on γa => exact (rbOwnIn_auth_split_protected d'.γB r).1
  wp_apply (wp_authRecoverM_chan ChOld s ast aubl sfv.lg E γr ua A A' d d'
      (mvcc.api.mvccW d'.gx) PkClose g
      (((backend.rbData d.P D).insert go!"lease" lb).insert go!"alarm" ∅) hkb hany hon
      (snapAuthImgR_of _ γr d.P D A A' hauthI) hAA' (by rw [hP']; exact halbi.2)
      Hlgnn Hgnn hRecOn PrClose (fun hg => (hgate hg).elim) (fun n => n ≠ mvcc.leaseName) K (hsplit _))
    $$ [HauR HoAu Hauar HnOh HnPl HthT HnRB HnRA HnTok HoOh]
    as ⟨HnAu, HnOh, HnPl, HthT, HnRB, HoOh, Hauar⟩
  · rw [hP']; iframe #; iframe HauR HoAu Hauar HnOh HnPl HthT HnRB HoOh
    iunfold authRdSlots; rw [hP']
    iframe HnRA
    iexact HnTok
  ihave HnPl : backend.bkRPool (GF := etcdDistGF) d'.γB d.P d'.be $$ [HnPl]
  · rw [← hP']; iexact HnPl
  (try wp_auto)
  -- `s.cluster.SetBackend(schema.NewMembershipBackend(lg, newbe))`
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  wp_apply hNMB as %mbl ⟨#Hmblg, #Hmblb⟩
  icases toks_take d'.γB.wb 1 1 (by omega) $$ Hwb2' with ⟨-, Hwbm⟩
  ihave #Hmempkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  wp_apply membership.RaftCluster.wp_SetBackendPr cl d.be mbl sfv.lg d' (mvcc.api.mvccW d'.gx) PkClose
      (srvOpenQ E.authMode) K
      (((backend.rbData d.P D).insert go!"lease" lb).insert go!"alarm" ∅)
      (membership.memUrls (memBoot γr.raft.raft.boot)) PrClose
      (fun n h => ⟨kitSet_of _ n (clusterBkts_not_auth n h), fun he => lease_not_clusterBkts (he ▸ h)⟩) (by rw [hP']; exact hmbP.1) (by rw [hP']; exact hmbP.2.1)
      (by rw [hP']; exact hmbP.2.2)
    $$ [HoCl HnOh Hwbm HnRB] as ⟨HnCl, HnOh, HnRB⟩
  · ihave HnRB := backend.rbOwnIn_part (GF := etcdDistGF) _ K _ $$ HnRB
    rw [hP']; iframe #; iframe HoCl HnOh HnRB
    isplitr
    · ipureintro; exact Hlgnn
    isplitl [Hwbm]
    · iunfold backend.wbTok; iexact Hwbm
    ipureintro
    refine ⟨?_, ?_, ?_⟩ <;>
      rw [GMap.lookup_insert_ne _ _ (by decide), GMap.lookup_insert_ne _ _ (by decide)]
    · exact hmemb.1
    · exact hmemb.2.1
    · exact hmemb.2.2
  (try wp_auto)
  -- `go func() { … oldbe.Close() … }()`: the old backend closed, every share of its open token back
  imod ((typedPointsto_dfractional (GF := etcdDistGF) lg_ptr sfv.lg).dfractional_persist (DFrac.own 1))
    $$ lg with #Hlgp
  iunfold apply.bkRT at HoAT
  icases HoAT with ⟨-, HoS1⟩
  iunfold apply.bkRT at HoMon
  icases HoMon with ⟨-, HoS2⟩
  have hd2 : d2.γB = d.γB := congrArg Prod.fst Hd2
  rw [hd2, mvcc.api.etcdStorage_rest]
  ihave ⟨%Bo, %HBo⟩ := isServerM_names _ _ _ _ _ _ _ Lk PrOld (CIP := CIP) (HkS := HkS) (TMs := TMo) (TMh := TMoh) $$ Hsrv
  obtain ⟨hBo, hBo1, hBo2⟩ := HBo
  have hBod : Bo = d := srvBkTie_inj Bo d (hBo.symm.trans hkb)
  subst Bo
  ihave HoMeta := applyMeta_share γ _ d.γB hBo1 hBo2 $$ Hmo
  ihave HoPl := backend.bkRPool_shares d.γB d.P d.be $$ [HoPl HoMeta HoOB]
  · iframe HoPl HoMeta HoOB
  icases HoPl with ⟨-, HoPs⟩
  ihave HoO1 : backend.bOpen (GF := etcdDistGF) d.γB 1 $$ [HoOh HoPs HoRest HoS1 HoS2]
  · iapply (backend.bOpen_one_pool d.γB).2
    iframe HoOh HoPs
    iapply (rdStock_split2 _).2
    iframe
  iunfold srvBeRO at HoRO
  icases HoRO with ⟨%gxo, %Pko, %Pro, #HoB, -⟩
  wp_apply wp_fork $$ [oldbe HoO1]
  · wp_apply wp_with_defer as %defer2 defer2
    (try wp_auto)
    wp_apply hInfo $$ []
    · iexact Hlgz
    (try wp_auto)
    iunfold srvStopChansM at HoSC
    icases HoSC with ⟨%PrC, %HkC0, #HbC, -, #HsC, -⟩
    ihave #HbC := backend.isBackendS_isBackend _ _ _ _ _ _ d.be PrC $$ HbC
    icases backend.isBackend_S d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γ (TMo γ.ph d.γB d.P iprop(True) (fun _ => iprop(True))))
      d.be PrC $$ HbC with ⟨%Pkh, %Sv, %HkC, #HbS⟩
    wp_apply hClose d.γB d.P (mvcc.api.mvccW d.gx) (batchLockInv γ (TMo γ.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) Pkh Sv
      PrC HkC d.be iprop(True) iprop(True) $$ [HoO1] as %cerr ⟨-, Hcerr⟩
    · iframe #; iframe HoO1
      isplitr
      · itrivial
      iapply backend.commitReq_true
    icases Hcerr with ⟨%Dc, -, (⟨%h, -⟩ | %h)⟩
    rotate_left
    · exact absurd hsop.2.2 h
    have hcerr : cerr = GoInterface.nil := h
    subst hcerr
    (try wp_auto)
    wp_apply hInfo $$ []
    · iexact Hlgz
    (try wp_auto)
    ipureintro; trivial
  (try wp_auto)
  -- `s.cluster.Recover(api.UpdateCapability)`: the image's members
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  ihave #Hapipkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api $$ []
  · iPkgInit
  have himg' : membership.clusterImageOk
      ((((backend.rbData d.P D).insert go!"lease" lb).insert go!"alarm" ∅)) memI := by
    unfold membership.clusterImageOk at himg ⊢
    rw [GMap.lookup_insert_ne _ _ (by decide), GMap.lookup_insert_ne _ _ (by decide),
      GMap.lookup_insert_ne _ _ (by decide), GMap.lookup_insert_ne _ _ (by decide),
      GMap.lookup_insert_ne _ _ (by decide), GMap.lookup_insert_ne _ _ (by decide)]
    exact himg
  ihave Hlease := (backend.rbCell_congr true d'.γB mvcc.leaseName
    ((backend.rbData d.P D).insert go!"lease" lb)
    (((backend.rbData d.P D).insert go!"lease" lb).insert go!"alarm" ∅)
    (by symm; rw [GMap.lookup_insert_ne _ _ (by decide)])).1 $$ Hlease
  icases rbOwnIn_kit_rest_protected E.authMode d'.γB _ $$ [$HnRB $Hlease]
    with ⟨HnRC, HnRB⟩
  ihave HoVt := membership.clusterVerTie_mono cl (fun h => apply.clusterVerIn_congr
    (show (((backend.rbData d.P D).insert go!"lease" lb).insert go!"alarm" ∅).lookup go!"cluster" =
        (backend.rbData d.P D).lookup go!"cluster" by
      rw [GMap.lookup_insert_ne _ _ (by decide), GMap.lookup_insert_ne _ _ (by decide)]) (hverk h)) $$ HoVt
  wp_apply hCRec cl d' (mvcc.api.mvccW d'.gx) PkClose PrClose
      ((((backend.rbData d.P D).insert go!"lease" lb).insert go!"alarm" ∅)) _ memI (membership.memUrls (memBoot γr.raft.raft.boot)) himg' hurl hmsz hvoters
      (by rw [hP']; exact hmbP.2.2) (by rw [hP']; exact hmbP.1) (by rw [hP']; exact hmbP.2.1)
    $$ [HnCl HnPl HthT HnRC HnTokC HoMem HoVt] as ⟨HnCl, HnPl, HthT, HnRC, -, HnMem, HnVt⟩
  · rw [hP']; iframe Hclgz; iframe #; iframe HnCl HnPl HthT HnRC HnTokC HoMem HoVt
  (try wp_auto)
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  -- `s.r.transport.RemoveAllPeers()`
  ihave #Hrhpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
  · iPkgInit
  wp_apply hRAP γn t c rs $$ [Htlive] as Htlive
  · iframe #; iframe
  (try wp_auto)
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  -- `for _, m := range s.cluster.Members() { … s.r.transport.AddPeer(m.ID, m.PeerURLs) }`
  ihave #Hmbpkg : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  wp_apply (members_wp_dir hMem cl memI ps dir Hmembers) $$ [HnMem] as %msl ⟨%mps, %Hmps, Hmsl, Hmso, HnMem⟩
  · iframe #; iframe HnMem
  icombine HnMem HnVt as HnMem
  (try wp_auto)
  ihave %Hmsll := ownSlice_len _ _ _ $$ Hmsl
  simp only [List.length_map] at Hmsll
  ihave IH2 : iprop(∃ (n : w64) (mm : Loc) (L : List w64), "i" ∷ i_ptr ↦ n ∗ "m" ∷ m_ptr ↦ mm ∗
      "#s" ∷ s_ptr ↦□ s ∗
      "Htlive" ∷ trLive γn t c L ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z msl.len ∧ L.length ≤ (sint.Z n).toNat⌝ ∗
      "%Hcov" ∷ ⌜∀ (k : Nat) (p : Loc × w64), k < (sint.Z n).toNat → mps[k]? = some p →
        p.2 ≠ idm → p.2 ∈ L⌝) $$ [i m s Htlive]
  · iexists W64 0, _, []
    iframe i m s Htlive
    ipureintro
    refine ⟨⟨by decide, by have := Hmsll.2; word, by simp⟩, fun k p hk _ _ => ?_⟩
    exact absurd hk (by simp)
  iapply wp_fupd
  wp_join (iprop(∃ (L : List w64), "#s" ∷ s_ptr ↦□ s ∗
      "Hmsl" ∷ msl ↦* List.map Prod.fst mps ∗
      "Hmso" ∷ ([∗list] p ∈ mps, memberDirIs (GF := etcdDistGF) dir p.fst p.snd) ∗
      "Htlive" ∷ trLive γn t c L ∗
      "%Hcov" ∷ ⌜∀ f, (netRh γn).member f → f ≠ idm → f ∈ L⌝))
    at (App (App (App (Val doFor) _) _) _) with [Hmsl Hmso IH2]
    as ⟨%L, #s, Hmsl, Hmso, Htlive, %Hcov⟩
  · wp_for IH2
    wp_if_destruct
    all_goals (try (replace Hif : sint.Z n < sint.Z msl.len := of_decide_eq_true (go.intoVal_inj Hif)))
    all_goals (try (replace Hif : ¬ sint.Z n < sint.Z msl.len := of_decide_eq_false (go.intoVal_inj Hif)))
    all_goals (try simp only [if_decide_bool_eq_false, if_decide_bool_eq_true, Hif, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte, ite_true, ite_false])
    all_goals (try wp_auto)
    · obtain ⟨px, Hpx⟩ : ∃ px, mps[(sint.Z n).toNat]? = some px :=
        ⟨_, List.getElem?_eq_getElem (by unfold sint.nat at Hmsll; word)⟩
      have Hmx : (mps.map Prod.fst)[(sint.Z n).toNat]? = some px.1 := by
        rw [List.getElem?_map, Hpx]; rfl
      have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z msl.len := ⟨Hn.1, Hif⟩
      have Hn1 : (sint.Z (n + W64 1)).toNat = (sint.Z n).toNat + 1 := by
        unfold sint.nat at Hmsll; word
      have Hpxps : px.2 ∈ ps := by
        rw [← Hmps]; exact List.mem_map.2 ⟨px, List.mem_of_getElem? Hpx, rfl⟩
      simp only [Hbnd, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index _ (sint.Z n) _ _ px.1 Hn.1 $$ [Hmsl] as Hmsl
      · iframe Hmsl; ipureintro; exact Hmx
      icases (BigSepL.bigSepL_lookup_acc_impl
          (Φ := fun _ (p : Loc × w64) => memberDirIs (GF := etcdDistGF) dir p.1 p.2) Hpx)
        $$ Hmso with ⟨Hmo, Hmso⟩
      iunfold memberDirIs at Hmo
      icases Hmo with ⟨%Hmnn, %mpu, %mcu, %mil, %mnm, %mpus, %mcus, Hmid, Hmpu, Hmil, Hmnm, Hmcu, Hmpus, Hmcus, %Hmok⟩
      (try wp_auto)
      wp_apply hMID s idm $$ []
      · iframe #
      (try wp_auto)
      wp_if_destruct
      · ihave Hmso : iprop([∗list] p ∈ mps, memberDirIs (GF := etcdDistGF) dir p.1 p.2)
            $$ [Hmso Hmid Hmpu Hmil Hmnm Hmcu Hmpus Hmcus]
        · ihave Hmso := Hmso $$ %(fun (_ : Nat) (p : Loc × w64) => memberDirIs (GF := etcdDistGF) dir p.1 p.2)
          iapply Hmso
          · iintro !> %k %y %_ %_ H; iexact H
          · iunfold memberDirIs
            isplitl []
            · ipureintro; exact Hmnn
            iexists mpu, mcu, mil, mnm, mpus, mcus
            iframe; ipureintro; exact Hmok
        wp_for_post
        iframe
        iexists n + W64 1, _, L
        iframe
        iframe s
        ipureintro
        refine ⟨⟨by word, by word, by omega⟩, ?_⟩
        rw [Hn1]
        exact membersCov_step mps _ L L _ px Hpx Hcov (fun _ h => h) (fun h => absurd rfl h)
      · have Hpid : px.2 ≠ idm := by simpa using Hif
        obtain ⟨Hne, Hpl, Hown, Hpm⟩ :=
          addPeer_dir γn dir hdir hdok ps hps px.2 Hpxps mpus Hmok
        wp_apply (hAP γn t c L px.2 mpu (DFrac.own 1) mpus Hne Hpl Hown
            (by rw [hlid]; exact fun h => Hpid h.symm) Hpm) $$ [Htlive Hmpus]
          as ⟨Htlive, Hmpus⟩
        · iframe Htlive Hmpus
        (try wp_auto)
        ihave Hmso : iprop([∗list] p ∈ mps, memberDirIs (GF := etcdDistGF) dir p.1 p.2)
            $$ [Hmso Hmid Hmpu Hmil Hmnm Hmcu Hmpus Hmcus]
        · ihave Hmso := Hmso $$ %(fun (_ : Nat) (p : Loc × w64) => memberDirIs (GF := etcdDistGF) dir p.1 p.2)
          iapply Hmso
          · iintro !> %k %y %_ %_ H; iexact H
          · iunfold memberDirIs
            isplitl []
            · ipureintro; exact Hmnn
            iexists mpu, mcu, mil, mnm, mpus, mcus
            iframe; ipureintro; exact Hmok
        wp_for_post
        iframe
        iexists n + W64 1, _, L ++ [px.2]
        iframe
        iframe s
        ipureintro
        refine ⟨⟨by word, by word, by simp only [List.length_append, List.length_singleton]; omega⟩, ?_⟩
        rw [Hn1]
        exact membersCov_step mps idm L (L ++ [px.2]) _ px Hpx Hcov
          (fun x hx => List.mem_append_left _ hx) (fun _ => List.mem_append_right _ (by simp))
    · first
      | wp_join_done
      | simp only [decide_eq_false Hif, _root_.decide_true, ↓reduceIte]
        isplitl []; · itrivial
      iexists L
      iframe
      iframe s
      ipureintro
      exact membersCov_done γn dir hdir ps hps mps Hmps idm L (sint.Z n).toNat
        (by have h1 : mps.length = (sint.Z msl.len).toNat := Hmsll.1; omega) Hcov
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  -- the progress at the snapshot
  wp_apply hGT $$ [Hsm] as -
  · iframe #
  (try wp_auto)
  wp_apply hGI $$ [Hsm] as -
  · iframe #
  (try wp_auto)
  ihave #Hsm0 := Hsm
  iunfold smOpt at Hsm
  icases Hsm with (%Hsmnil | Hsmp)
  · exfalso; rw [Hsmnil.2] at hi; simp at hi
  iunfold smPts at Hsmp
  icases Hsmp with ⟨%spc, %spi, %spt, %suf2, %Hsmnn, #HsC, #Hsc, -⟩
  iunfold epConfState at Hcs0
  icases Hcs0 with ⟨Hcs0, -⟩
  (try wp_auto)
  -- `s.uberApply = s.NewUberApplier()`
  ihave #HalG := alarmGetIs_empty hAG al d'.be $$ [$Halpkg $HisAl]
  ihave #HquotaBe := apply.quotaBackend_of_isBackend (Pr := PrClose) _ _ _ _ _ $$ HnB
  wp_apply hNUA s sfv.lg al cl _ _ _ _ _ fg quota wad (DFrac.own (1 : Qp).half)
      (alarmEmpty al d'.be) true hbuq
    $$ [HbeA HnAl] as %ua' ⟨HbeA, HnAl, %up', %opts', %Hua', %Hopts', Hube⟩
  · iframe #; iframe HbeA HnAl
  let ChClose := {srvApi.srvChan (GF := etcdDistGF) (snapγ γ π0 d'.γB) ρ.lw with loan := true}
  ihave Hube : iprop(∀ (E1 : apply.AEnv etcdDistGF) (γk1 : KVNames) (γ1 : ApplyNames) (ci1 : Loc) (cl1 : Cluster),
      apply.backendOptsOk E1 ChClose opts' -∗ srvLpCtx s γk1 γ1 ci1 cl1 E1 -∗
      apply.uberIs E1 ChClose up' opts' ∗ apply.uberOwn E1 ChClose up' (apply.alarmChain E1.authOn false false))
      $$ [Hube]
  · iintro %E1 %γk1 %γ1 %ci1 %cl1 Hbo Hlp
    icases Hube $$ %E1 %ChClose %γk1 %γ1 %ci1 %cl1 Hbo Hlp with ⟨Hu, %ns, %cr, %hz, Ho⟩
    obtain ⟨rfl, rfl⟩ := hz trivial
    iframe Hu Ho
  (try wp_auto)
  -- the deferred "applied snapshot" log and the gauge's `Dec`
  wp_apply hU64 as %fd1 -
  wp_apply hU64 as %fd2 -
  wp_apply hGI $$ [Hsm0] as -
  · iframe #
  wp_apply hU64 as %fd3 -
  wp_apply hGT $$ [Hsm0] as -
  · iframe #
  wp_apply hU64 as %fd4 -
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [fd1, fd2, fd3, fd4]
  isplitr
  · ipureintro; rfl
  iintro %fsld ⟨-, -⟩
  (try wp_auto)
  wp_apply hInfo $$ []
  · iexact Hlgz
  (try wp_auto)
  wp_apply HDec
  (try wp_auto)
  subst Hua'
  imodintro
  wp_pures
  iapply HΦ
  iframe Hrcv HthT Hboot Hrtm Hclh Hle
  ihave HnPl : backend.bkRPool (GF := etcdDistGF) d'.γB d'.P d'.be $$ [HnPl]
  · rw [hP']; iexact HnPl
  ihave #HnFreeze : srvFreezeCert (GF := etcdDistGF) (snapγ γ π0 d'.γB) d'.P PrClose
      (incomingCert γr k0 γ π0 d.P d'.γB) $$ []
  · rw [hP']
    iapply incomingFreeze γr k0 ρ.lw γil γ π0 d'.γB d.P hP.2.2.2
    iframe Hinv Hreg'
    iframe #
  ihave #HnFile' : backend.bFile (GF := etcdDistGF) d'.γB (config.backendPathOf cfg.DataDir') $$ []
  · iexact HnFile
  ihave #HnSCE : backend.isStopChansM (GF := etcdDistGF) d'.γB d'.P (mvcc.api.mvccW d'.gx)
      PkClose d'.be (some iN) PrClose $$ []
  · first | iexact HnSC | rw [hP']; iexact HnSC
  iunfold incomingWalkPost
  rw [hlb]
  isplitr [HwT]
  rotate_left
  · iexact HwT
  iexists d', π0, g, up', opts', L, spc, w0, RD0, sfv.lg, ua, iN, J
  isplitr
  · ipureintro
    obtain ⟨h1, h2, h3⟩ := Hopts'
    exact ⟨hP', rfl, hcm', rfl, hbr', Hcov, Hgnn, h1, h2.trans Hkveq.symm, h3⟩
  isplitr; · iExactEq Hstamp; rfl
  isplitr
  · first | iExactEq HnBS; rfl | rw [hP']; iExactEq HnBS; rfl
  isplitr; · iExactEq HnFreeze; rfl
  isplitr; · iExactEq HhkAtN; rfl
  isplitr; · iexact Hhkf
  isplitr; · iExactEq HnSCE; rfl
  isplitr; · iExactEq HCI'; rfl
  isplitr; · iExactEq HhkS; rfl
  iunfold srvBemuReaderAt
  iframe
  iframe #
end X04
end memberPin
end Perennial.EtcdGrove.etcd_dist.Skel

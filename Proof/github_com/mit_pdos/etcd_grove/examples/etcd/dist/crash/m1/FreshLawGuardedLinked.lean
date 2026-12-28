module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberGuardedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptRows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.NewServerFreshGuardedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealFreshLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshExistStep
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshStepLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUInst
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.HostLaw
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashesLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasSha256 etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04

open go_etcd_io.etcd.server.v3.etcdserver.cindex WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- A successful first start returns the pinned writer and the corresponding
WAL view to the fresh branch of the member's built server. -/
theorem newServerFresh_law_guarded_lx [π : NetProtoGS] (a : Inputs)
    (hcw : ∀ L γw γf h, a.codeWF L γw γf h =
      codeWFL (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd L γw γf h)
    (hsd : ∀ L γw γd γf, (a.seams L γw γd γf).Sd =
      (letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
        bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf))
    (Hd : d.WellFormed)
    (hcret : c.γk.cret = cretOf d)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d)
    {lm : lease.Mode} (hlx : leaseModeOk d lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hSO : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm) (Hfips : crypto.fips140.GodebugFips140Off)
    -- (#99 boot6, 2026-12-19) the #99 premises, bundled (`CorruptLaws.lean`; the landing gate)
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    (Addr : IProp etcdDistGF := memberAddrD c d i)
    (withRaft : Bool := false) :
    newServerFresh.law (ImgR.IB (memberGuarded c d bl i π a)) c d bl i lm d.cfg.auth Addr withRaft := by
  refine fresh_law_of c d bl i a lm Addr withRaft fun L hL h3 rb cv lg => ?_
  let X := extra c d bl i (pinInputs a)
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hLend := facadeI_codeRLend_at c d bl i (image c d bl) (⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ : BackendPU etcdDistGF)
    (W64 0) X (member c d bl i (pinInputs a)) (atCtx L) rfl
  exact fresh_callE c d bl i a (errNe (GF := etcdDistGF)) (fun _ => True) (fun _ _ => trivial) hsd Hd hcret hb Henv hlx hprefix hSO Hfips hCL Addr withRaft rb cv lg L hL h3
   (Perennial.EtcdGrove.NewServer.wp_proofFreshGuardedErr (G := G) (π := π) (fun _ => True) errNe c d bl i a hcw L h3 hb errAny_errNe
    (fun lw γil γkv => fresh_callWriter c d bl i (pinInputs a) lw γil γkv (atCtx L) rfl h3 hb)
    zap.Logger.wp_Error zap.wp_Error zap.Logger.wp_Info zap.Logger.wp_Warn
    v2stats.wp_NewServerStats membership.RaftCluster.wp_String v2stats.wp_NewLeaderStats
    types.ID.wp_String bootstrappedRaft.wp_newRaftNode srvApi_wp_Ready srvApi_wp_Advance
    srvApi_wp_Stop srvApi_wp_Tick srvApi_wp_ReadIndex types.URLs.wp_StringSlice
    idutil.wp_NewGenerator notify.wp_NewNotifier wp_addFeatureGateMetrics
    prometheus.GaugeVec.wp_With membership.RaftCluster.wp_SetVersionChangedNotifier
    EtcdServer.wp_Logger config.ServerConfig.wp_ReqTimeout EtcdServer.wp_FeatureEnabled
    time.Duration.wp_Seconds math.wp_Ceil lease.wp_NewLessorAt (authSrvTPAtHErr_errNe true srv_auth_tp_onH)
    srv_uber_kit_on
    mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds
    mvcc.api.mvccApi_shapes_law
    mvcc.api.mvccApi_mvccReaders_split_law_holds mvcc.api.mvccApi_mvccRevSlots_split_law_holds mvcc.api.mvccApi_mvccClosed_rest_law_holds
    wp_newCorruptionChecker
    (fun _ => mvcc.api.watchableStore.HashStorage.wp_linked_answerH) schema.wp_NewAuthBackend v3compactor.wp_New
    EtcdServer.wp_restoreAlarmsObs EtcdServer.wp_NewUberApplier
    EtcdServer.wp_loadLeaseClaim backend.backend.wp_SetTxPostLockInsideApplyHook
    config.ServerConfig.wp_PeerDialTimeout membership.RaftCluster.wp_ID membership.RaftCluster.wp_Version
    (rafthttp.Transport.Start.specErrT_of_specErr errNe _ rafthttp.Transport.wp_Start) rafthttp.Transport.wp_AddRemote rafthttp.Transport.wp_AddPeer
    rafthttp.peer.wp_stop rafthttp.remote.wp_stop mvcc.api.mvccApi_watchableStore_Close_wp_api
    schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
    lease.lessor.wp_GetLease lease.lessor.wp_Attach lease.lessor.wp_Detach
    lease.lessor.wp_SetRangeDeleter lease.lessor.wp_Lookup lease.lessor.wp_GrantDomain
    lease.lessor.wp_Checkpoint lease.Lease.wp_TTL lease.lessor.wp_Promote lease.lessor.wp_Demote
    lease.lessor.wp_ExpiredLeasesC backend.backend.wp_ConcurrentReadTx backend.backend.wp_ReadTx
    backend.backend.wp_BatchTx backend.backend.wp_ForceCommit backend.backend.wp_Size
    backend.backend.wp_SizeInUse backend.concurrentReadTx.wp_RLock
    backend.concurrentReadTx.wp_RUnlock backend.concurrentReadTx.wp_UnsafeRange
    backend.readTx.wp_RLock backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
    backend.batchTxBuffered.wp_LockInsideApply backend.batchTxBuffered.wp_LockOutsideApply
    backend.batchTxBuffered.wp_UnsafeSeqPut backend.batchTxBuffered.wp_Unlock
    backend.batchTxBuffered.wp_UnsafeRange backend.batchTxBuffered.wp_UnsafeCreateBucket
    srvApi_wp_Propose EtcdServer.wp_MemberID EtcdServer.wp_Leader EtcdServer.wp_Term
    EtcdServer.wp_ForceSnapshot consistentIndex.wp_ConsistentIndex EtcdServer.wp_ClusterVersion
    srvApi_wp_MemSnapshot srvApi_wp_ApplyConfChange srvApi_wp_MemInitialState
    srvApi_wp_MemLastIndex srvApi_wp_MemFirstIndex srvApi_wp_MemTerm srvApi_wp_MemEntries
    srvApi_wp_Step srvApi_wp_ReportUnreachable srvApi_wp_ReportSnapshot EtcdServer.wp_Process
    EtcdServer.wp_IsIDRemoved EtcdServer.wp_ReportUnreachable EtcdServer.wp_ReportSnapshot
    backend.batchTxBuffered.wp_UnsafeDelete lease.lessor.wp_RevokeDomain v3alarm.AlarmStore.wp_Get
    bootstrappedServer.wp_Close
    backend.backend.wp_LockForSafeRangeDelete
    backend.backend.wp_UnlockForSafeRangeDelete
    backend.batchTxBuffered.wp_UnsafePut EtcdServer.wp_Compact
    raftNode_of_StartNode_law_holds srvTermPos_of_cluster_holds wp_clusterRestLaw membership.RaftCluster.wp_MembersMem
    bootstrappedServer.wp_CloseTag hLend)

/-- `newServerFresh_law_guarded_lx` at the deployment's own lease mode. -/
theorem newServerFresh_law_guarded [π : NetProtoGS] (a : Inputs)
    (hcw : ∀ L γw γf h, a.codeWF L γw γf h =
      codeWFL (G := G) (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i).γsd L γw γf h)
    (hsd : ∀ L γw γd γf, (a.seams L γw γd γf).Sd =
      (letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
        bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf))
    (Hd : d.WellFormed)
    (hcret : c.γk.cret = cretOf d)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d)
    {lm : lease.Mode} (hlm : lmOf d = lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hSO : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm) (Hfips : crypto.fips140.GodebugFips140Off)
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) :
    newServerFresh.law (ImgR.IB (memberGuarded c d bl i π a)) c d bl i lm d.cfg.auth :=
  newServerFresh_law_guarded_lx c d bl i a hcw hsd Hd hcret hb Henv (Or.inr hlm) hprefix hSO Hfips hCL

end X04

/-- Both startup paths serve the selected client address. They return a
reader for this backend and identify the Raft log used by the service. -/
theorem Stage1.liveLaws [π : NetProtoGS] (c : ClusterNames) (d : Deployment)
    (bl : List LogEntry) (i : Nat) (Addr : IProp etcdDistGF)
    (Hd : d.WellFormed) (hcret : c.γk.cret = cretOf d)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d)
    {lm : lease.Mode} (hlx : leaseModeOk d lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hs : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm) (Hfips : crypto.fips140.GodebugFips140Off)
    -- (#99 boot9) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds` (the landing gate)
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) (pub : Bool := decide (lm ≠ .none))
      (backup : Bool := false)
      (stop : Bool := false) :
    Robust.MemberDiskI.Laws (ImgR.IB (Stage1.realRGuarded (G := G) d π bl c i))
      c d bl i d.cfg.auth lm Addr (some (if backup then X04.backupAt c else etcd_dist.server.liveDfAt)) pub (wt := false) (stop := stop) := by
  let a := Stage1.inputs Stage1.seamsX π bl c d i
  apply laws_imgR (Stage1.realRGuarded (G := G) d π bl c i) c d bl i
  exact X04.hypsGuarded_lx c d bl i a Hd hcret hb Henv hlx hprefix hs hCL Addr true
    (X04.newServerFresh_law_guarded_lx c d bl i a (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) Hd hcret hb Henv hlx hprefix hs Hfips hCL Addr true) pub backup stop

end member
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The #99 premises at every dist machine's instances** (#99 boot6, 2026-12-19; the lead's ruling): `corruptLinks.law`
(`CorruptLaws.lean`) at the boot's instances and any heap. A hypothesis of the crash boot theorems on the #99 branches
only, up to `etcdBootCOff_retention`/`_mono`/`_revocable`; THE LANDING GATE: `corruptLinks_law_holds` must discharge
it before #99 lands. -/
abbrev distCorruptLinks.law : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions],
      letI := etcdNetExtsCrashInterpD4b
      ∀ [G : GooseGlobalGS .hasLC etcdDistGF] (L : GooseLocalGS etcdDistGF),
        letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; CorruptionCheck.corruptLinks.law (GF := etcdDistGF)


/-- **The second arm of every dist member** (mainarm, 2026-12-28; plan piece J): `server.MainDeploymentLogger` runs each member either by
`MainLogger` or by etcd's own `main` (`EtcdMain`), at random; theorem A takes the second arm as `Robust.EtcdMainArm` at the member's
realization (`Stage1.realRGuarded`), at the laws' premises, for the deployment `d.withClientPlan input` that runs (`Nonempty`: the arm is data). Proved: `Stage1.distMainArm_law_holds` (`EtcdMainArmLinked.lean`),
which the crash boot theorems take as a hypothesis because it is proved above them. -/
abbrev distMainArm.law : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions],
      letI := etcdNetExtsCrashInterpD4b
      ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (input d : Deployment) (bl : List LogEntry) (c : ClusterNames) (i : Nat)
        (lm : lease.Mode), d.WellFormed → c.γk.cret = cretOf d → receiptBound etcdDistGF ≤ etcdSteps → EtcdEnv d → leaseModeOk d lm →
        (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
        Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm → crypto.fips140.GodebugFips140Off → net.http.godebugHttpmuxgo121 ≠ go!"1" →
        Nonempty (Robust.EtcdMainArm (ImgR.IB (Stage1.realRGuarded (G := G) d π bl c i)) c d (d.withClientPlan input) bl i none (memberAddrD c d i))

/-- **Both arms of every member of a deployment `d` without Maintenance clients** (`Robust.MemberArms`): `distMainArm.law` and, if `d` has a
discovery service, the two calls at the configuration that names it. -/
abbrev distMemberArms.law (d : Deployment) : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions],
      letI := etcdNetExtsCrashInterpD4b
      ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (input : Deployment) (bl : List LogEntry) (c : ClusterNames) (i : Nat)
        (lm : lease.Mode), d.WellFormed → c.γk.cret = cretOf d → receiptBound etcdDistGF ≤ etcdSteps → EtcdEnv d → leaseModeOk d lm →
        (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
        Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm → crypto.fips140.GodebugFips140Off → net.http.godebugHttpmuxgo121 ≠ go!"1" →
        Nonempty (Robust.MemberArms (ImgR.IB (Stage1.realRGuarded (G := G) d π bl c i)) c d (d.withClientPlan input) bl i none (memberAddrD c d i))

theorem distMemberArms.ofDirect {d : Deployment} (h : d.discovery = []) (hEM : distMainArm.law) : distMemberArms.law d := by
  intro _ _ _ _ G π input bl c i lm Hd hcret hb Henv hlx hprefix hs Hfips Hmux
  exact (hEM input d bl c i lm Hd hcret hb Henv hlx hprefix hs Hfips Hmux).map (Robust.MemberArms.ofDirect h)

/-- The two boot paths and all client machines, parameterized by the RPC
server proof for the deployment's auth mode. -/
theorem etcdBootCMode_of_serve (au : Bool) (lm : lease.Mode)
    -- (#99 boot6) the #99 premises, bundled (`CorruptLaws.lean`; the landing gate)
    (hCL : distCorruptLinks.law)
    -- (mainarm) `embed`'s initializer, now part of the server's, and every member's second arm
    (hhost : netutil.GetDefaultHost.law)
    (hServe : ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions],
      letI := etcdNetExtsCrashInterpD4b
      ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (L : GooseLocalGS etcdDistGF),
        Serve_dist.specAtMode (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) au lm) :
    EtcdBootCAt (fun d => d.NoMaint ∧ d.cfg.auth = au ∧ lmOf d = lm ∧ distMemberArms.law d) := by
  intro _ _ _ _ _ _ _ _ _ d Hd Hcls σs σc σn Hp Hfips Hmux G π hb
  obtain ⟨hlegacy, ha, hlm, hEM⟩ := Hcls
  have Hcls := And.intro ha hlm
  have he : EtcdEnv d := by
    obtain ⟨_, _, h, _⟩ := Hp
    exact h
  refine etcdBootCMode_R_retention (wt := false) d Hd hlegacy Hcls.2 σs σc σn Hp Hfips Hmux hhost hb
    (fun π boot c i => ImgR.IB (Stage1.realRGuarded (G := G) d π boot c i))
    ?_ (fun _ _ => rfl) ?_ (hCL (G := G))
    (fun boot c i hcret hprefix hs => Classical.choice (hEM d boot c i lm Hd hcret hb he (Or.inr Hcls.2) hprefix hs Hfips Hmux))
  · intro π bl c i hcret hprefix hs
    let a := Stage1.inputs Stage1.seamsX π bl c d i
    apply laws_imgR (Stage1.realRGuarded (G := G) d π bl c i) c d bl i
    exact X04.hypsGuarded c d bl i a Hd hcret hb he Hcls.2 hprefix hs
      (hCL (G := G))
      (X04.newServerFresh_law_guarded c d bl i a (fun _ _ _ _ => rfl)
        (fun _ _ _ _ => rfl) Hd hcret hb he Hcls.2 hprefix hs Hfips (hCL (G := G))) (d.mayStopAt i)
  · intro π L
    rw [Hcls.1]
    exact hServe L

theorem etcdBootCNone_of_serve (au : Bool)
    (hCL : distCorruptLinks.law) (hhost : netutil.GetDefaultHost.law)
    (hServe : ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions],
      letI := etcdNetExtsCrashInterpD4b
      ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (L : GooseLocalGS etcdDistGF),
        Serve_dist.specAtNone (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) au) :
    EtcdBootCAt (fun d => d.NoMaint ∧ d.cfg.auth = au ∧ lmOf d = .none ∧ distMemberArms.law d) := by
  exact etcdBootCMode_of_serve au .none hCL hhost hServe

/-- Both startup paths accept the deployment's configured compactor. -/
theorem etcdBootCOff_retention
    -- (#99 boot6, 2026-12-19; the lead's ruling) the #99 premises, bundled (`CorruptLaws.lean`): a hypothesis on the
    -- #99 branches only, until `corruptLinks_law_holds` discharges it (THE LANDING GATE)
    (hCL : distCorruptLinks.law) (hhost : netutil.GetDefaultHost.law) :
    EtcdBootCAt (fun d => d.NoMaint ∧ d.cfg.auth = false ∧ lmOf d = .none ∧ distMemberArms.law d) := by
  apply etcdBootCNone_of_serve false hCL hhost
  intro _ _ _ _ _ _ _ _ _ G π L
  exact Serve_dist.offNone_of_canon (hG := ⟨G, atCtx L⟩) (Stage1.hServe L)

/-- Stage 1 boot for the deployed member, with both startup paths supplied. -/
theorem etcdBootCOff_real [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment)
    (Hd : d.WellFormed) (hlegacy : d.NoMaint) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (σs σc σn : List state) (Hp : BootPremises d σs σc σn) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (hCL : distCorruptLinks.law) (hhost : netutil.GetDefaultHost.law) (hEM : distMainArm.law) :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
      ⊢ ([∗list] a ∈ d.addrs, Net.addrUnset a) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF) (Ps : Nat → IProp etcdDistGF),
          ⌜∀ (i : Nat) (m : Expr × state), (servers d σs)[i]? = some m →
            Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
              m.1 (extLocal Fs.fsExt m.2.world).env (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), (clients d σc ++ nodeMachines d σn)[j]? = some m →
            Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ servers d σs, ∀ L : GooseLocalGS etcdDistGF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
            Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ clients d σc ++ nodeMachines d σn, Ps j := by
  intro G hb
  have Hdisc : d.discovery = [] := by obtain ⟨_, h, _⟩ := Hp; exact h
  iintro Hs
  imod netProto_alloc ⊤ with ⟨%π, #Hreg⟩
  iapply (etcdBootCOff_retention hCL hhost d Hd ⟨hlegacy, Hcls.1, Hcls.2.1, distMemberArms.ofDirect Hdisc hEM⟩ σs σc σn Hp.at Hfips Hmux hb) $$ Hreg [] Hs
  iapply discAt_none Hdisc

end Perennial.EtcdGrove.etcd_dist.Skel
end

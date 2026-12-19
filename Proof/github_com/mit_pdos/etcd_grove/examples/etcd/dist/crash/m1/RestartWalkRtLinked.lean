/- Lean-first (no Rocq counterpart).

**Linked saved-CI selected restart walk + `NewServer` core (`X04.restart_linkedSelRt`, `X04.coreSelRt`,
`X04.newServer_law_imageSelRt_linked`)**:
connects `RestartRtLinked.restart_backend_Rt` (from ONLY `openCertBRRt`, dropping `openCertBRSel`) through:
1. `X04.restart_linkedSelRt`: `imgRestartSelRt.law` at `memberSelectedSeam` / `memberSelInst`
   (`RestartHypsPrQTM` -> `bootstrap.wp_restartWalkQS` -> `bootRestartG.okRKQS` -> `restartWalk_adapterQS` ->
   `bootContractRCQ` at `CIPs := ciSaved`, `TMs := rtMeta`, `Sel := ∃ g tag, bootSeal g i ∗ _`,
   `Pr := srvPrI`, `HkOk := srvHkRowPropI`, `qo := some (1/4)`).
2. `X04.coreSelRt`: links `NewServer.wp_proofRCoreSelRt` with `CISaved.wp_postlock_savedQ_ci` and all existing
   linked callees into `NewServer.specRCoreSelRt` (producing `gBoot`, `tag`, `bootSeal gBoot γA.m0.1`,
   `γA.rd = true`, and `srvBuiltRCL` at `TMs := rtMeta γ.cl tag`, `HkS := savedHookQ (1/4)`,
   `CIP := ciSavedAt gBoot γ.cl`, `PrW := srvPrI`, `Lk := writerLink`, `qo := some (1/4)`,
   `MS := srvMetaSnap γ.cl γA (rtMeta γ.cl tag)`).
3. `X04.newServer_law_imageSelRt_linked`: composes `X04.restart_linkedSelRt` + `X04.coreSelRt` +
   `X04.nodeStart` + `hBuiltSelRt` + `hFresh` into `Robust.MemberDiskI.newServer.law`, exposing the exact
   downstream boundary `builtR.selLawRt` (where `Start`/`run` + `applySnapshot` + `WriterStageLinked`
   consume the saved-CI runtime state).

Linking tier (`*Linked`). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartRtLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartWalkRtDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.NewServerRestartCoreSelRt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartWalkSelLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartNodeSelLinked

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000

noncomputable section

namespace Perennial.EtcdGrove

section congrRt
open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `bootContractRCQ` congruence for arbitrary `(CIPs, TMs, Sel)`. -/
theorem bootContractRCQ_congrTM {K K' : RestartSeam GF} {R : IProp GF}
    {cfg : go_etcd_io.etcd.server.v3.config.ServerConfig} {U : BootURLs} {γ : SrvRaft} {id : w64} {N : Nat}
    {dir : w64 → List GoString} {ρo : ReqNames} {rd : Bool}
    {Pr : ApplyNames → GMap GoString backend.BktData → IProp GF} {LkP : TLink GF → IProp GF}
    {HkOk : ApplyNames → backend.BParams → (backend.Data → IProp GF) → Prop} {qo : Option Qp}
    {T T' : ApplyNames → RestartSeam GF}
    {CIPs : GName → ApplyNames → w64 → w64 → w64 → IProp GF}
    {TMs : Option Nat → ApplyPhys → backend.BNames → backend.BParams → IProp GF → (w64 → IProp GF) → MetaCI → IProp GF}
    {Sel : w64 → ApplyNames → (GName → Option Nat → IProp GF) → IProp GF}
    (hPb : K.Pb = K'.Pb) (hEb : K.Eb = K'.Eb) (hQb : ∀ γA, (T γA).Qb = (T' γA).Qb) :
    bootContractRCQ K R cfg U γ id N dir ρo rd Pr LkP HkOk qo T CIPs TMs Sel =
      bootContractRCQ K' R cfg U γ id N dir ρo rd Pr LkP HkOk qo T' CIPs TMs Sel := by
  unfold bootContractRCQ
  rw [hPb, hEb]
  simp only [hQb]

end congrRt

end Perennial.EtcdGrove

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.etcdserver.cindex etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
open WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

/-- (I-R, I-W, I-B, I-S, I-CU) **The saved-CI selected restart `NewServer` core linked**, at every generation `L`:
links `NewServer.wp_proofRCoreSelRt` with `CISaved.wp_postlock_savedQ_ci` and all existing linked callees
(zero extra assumptions). -/
theorem coreSelRt [HasExt reflectExt] (L : GooseLocalGS etcdDistGF) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    NewServer.specRCoreSelRt (GF := etcdDistGF) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  exact NewServer.wp_proofRCoreSelRt zap.Logger.wp_Error zap.wp_Error zap.Logger.wp_Info zap.Logger.wp_Warn
    v2stats.wp_NewServerStats membership.RaftCluster.wp_String v2stats.wp_NewLeaderStats types.ID.wp_String_ptr
    srvApi_wp_Ready srvApi_wp_Advance srvApi_wp_Stop srvApi_wp_Tick srvApi_wp_ReadIndex types.URLs.wp_StringSlice
    idutil.wp_NewGenerator notify.wp_NewNotifier wp_addFeatureGateMetrics prometheus.GaugeVec.wp_With
    membership.RaftCluster.wp_SetVersionChangedNotifier EtcdServer.wp_Logger config.ServerConfig.wp_ReqTimeout
    EtcdServer.wp_FeatureEnabled time.Duration.wp_Seconds_ptr math.wp_Ceil lease.wp_NewLessorAt srv_auth_tp_onP
    srv_uber_kit_on mvcc.api.mvccApi_New_wp_proof mvcc.api.mvccApi_persistent_law_holds
    mvcc.api.mvccApi_mvccState_reachable_law_holds mvcc.api.mvccApi_shapes_law
    mvcc.api.mvccApi_mvccImage_fresh_law_holds mvcc.api.mvccApi_etcdStorage_openM_law_holds
    mvcc.api.mvccApi_backendRestM_open_law_holds mvcc.api.mvccApi_mvccReaders_split_law_holds
    mvcc.api.mvccApi_mvccRevTok_of_law_holds mvcc.api.mvccApi_mvccRevTok_persistent_law_holds
    mvcc.api.mvccApi_mvccClosed_rest_law_holds mvcc.api.mvccApi_mvccStorageFor_rest_law_holds wp_newCorruptionChecker
    mvcc.api.mvccApi_watchableStore_HashStorage_wp_api schema.wp_NewAuthBackend v3compactor.wp_New
    EtcdServer.wp_restoreAlarmsObs EtcdServer.wp_NewUberApplier
    (fun gBoot => wp_postlock_savedQ_ci gBoot (1 : Qp).half.half
      consistentIndex.wp_ConsistentApplyingIndex consistentIndex.wp_UnsafeConsistentIndex
      consistentIndex.wp_SetConsistentIndex)
    EtcdServer.wp_loadLeaseClaim backend.backend.wp_SetTxPostLockInsideApplyHook config.ServerConfig.wp_PeerDialTimeout
    membership.RaftCluster.wp_ID membership.RaftCluster.wp_Version rafthttp.Transport.wp_Start
    rafthttp.Transport.wp_AddRemote rafthttp.Transport.wp_AddPeer rafthttp.peer.wp_stop rafthttp.remote.wp_stop
    mvcc.api.mvccApi_watchableStore_Close_wp_api schema.bucket.wp_ID schema.bucket.wp_Name
    schema.bucket.wp_IsSafeRangeBucket lease.lessor.wp_GetLease lease.lessor.wp_Attach lease.lessor.wp_Detach
    lease.lessor.wp_SetRangeDeleter lease.lessor.wp_Lookup lease.lessor.wp_GrantDomain lease.lessor.wp_Checkpoint
    lease.Lease.wp_TTL lease.lessor.wp_Promote lease.lessor.wp_Demote lease.lessor.wp_ExpiredLeasesC
    backend.backend.wp_ConcurrentReadTx backend.backend.wp_ReadTx backend.backend.wp_BatchTx
    backend.backend.wp_ForceCommit backend.backend.wp_Size backend.backend.wp_SizeInUse
    backend.concurrentReadTx.wp_RLock backend.concurrentReadTx.wp_RUnlock backend.concurrentReadTx.wp_UnsafeRange
    backend.readTx.wp_RLock backend.readTx.wp_RUnlock backend.readTx.wp_UnsafeRange
    backend.batchTxBuffered.wp_LockInsideApply backend.batchTxBuffered.wp_LockOutsideApply
    backend.batchTxBuffered.wp_UnsafeSeqPut backend.batchTxBuffered.wp_Unlock backend.batchTxBuffered.wp_UnsafeRange
    backend.batchTxBuffered.wp_UnsafeCreateBucket srvApi_wp_Propose EtcdServer.wp_MemberID EtcdServer.wp_Leader
    EtcdServer.wp_Term EtcdServer.wp_ForceSnapshot consistentIndex.wp_ConsistentIndex EtcdServer.wp_ClusterVersion
    srvApi_wp_MemSnapshot srvApi_wp_ApplyConfChange srvApi_wp_MemInitialState srvApi_wp_MemLastIndex
    srvApi_wp_MemFirstIndex srvApi_wp_MemTerm srvApi_wp_MemEntries srvApi_wp_Step srvApi_wp_ReportUnreachable
    srvApi_wp_ReportSnapshot EtcdServer.wp_Process EtcdServer.wp_IsIDRemoved EtcdServer.wp_ReportUnreachable
    EtcdServer.wp_ReportSnapshot backend.batchTxBuffered.wp_UnsafeDelete lease.lessor.wp_RevokeDomain
    v3alarm.AlarmStore.wp_Get bootstrappedServer.wp_CloseTag EtcdServer.wp_Compact wp_clusterRestLaw
    membership.RaftCluster.wp_MembersMem

variable [π : NetProtoGS]

set_option maxHeartbeats 3200000 in
/-- I-W, I-F, I-B, I-S, I-R. **The saved-CI selected restart walk at the member's tickets** (`imgRestartSelRt.law`):
consumes ONLY `openCertBRRt` (NO `openCertBRSel`!), connects `restart_backend_Rt` through `RestartHypsPrQTM`,
`bootstrap.wp_restartWalkQS`, `bootRestartG.okRKQS`, and `restartWalk_adapterQS` into `bootContractRCQ` at
`(ciSaved, rtMeta, bootSeal, srvPrI, writerLink, srvHkRowPropI, some (1/4))`. -/
theorem restart_linkedSelRt [HasExt reflectExt] (a : Inputs) (Hd : d.WellFormed) (hs : Robust.MemberDiskI.StartOk c d bl)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (hso : storage.snapOpensOk)
    (hOpenCertRt : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ⊢ openCertBRRt (memberDataNU c d bl i) L) :
    imgRestartSelRt.law (member c d bl i (pinInputs a)) (seams G π bl c d i) c d i
      (fun γA L γw γd γf => memberSelectedSeam c d bl i π a L γw γd γf γA) (memberSelInst c d bl i) := by
  intro L x cfg U E hL ht
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro hW hI hpok hc hcfg
  haveI : ∀ γw γd, Persistent (memberReceipt (member c d bl i (pinInputs a)) L γw γd) := fun _ _ => by
    unfold memberReceipt memberInvU snapAvailR; infer_instance
  have hLat : atCtx L = L := by
    cases L; simp only [atCtx] at hL ⊢; subst hL; rfl
  iintro ⟨#Hpkg, #Hcf, Hcode⟩
  imod (restart_identity c d bl i (pinInputs a) L x E hs hI hpok) $$ [$Hcf $Hcode] with
    ⟨%γw, %γd, %γf, %r, %ρ, %hk, #Hrf, Hreg, HW, HD, HR, #Hrcpt⟩
  imodintro
  iunfold etcdstart.clusterFacts at Hcf
  icases Hcf with ⟨#Hrl, -⟩
  ihave %hbl := srvRaftLogInv_bootLen_pos ⟨c.γ, [], W64 0⟩ $$ Hrl
  ihave HW' : codeW c d bl i L γw γf $$ [HW]
  · iExactEq HW; rfl
  ihave ⟨HW, Hfacts⟩ := memberSelected_facts c d bl i π a L γw γd γf r x cfg hc.1 $$ [$HR $HW' $Hrcpt]
  ihave ⟨HW, Hrows⟩ := seam_code_rows c d bl i L γw γf $$ HW
  ihave ⟨HW, Hsd, -⟩ := seam_open_record c d bl i L γw γf $$ HW
  ihave ⟨HD, #Hfl⟩ := codeDBc_floorInv (memberDataNU c d bl i) (image c d bl) sameImage L γd γf
    (seamLbStar c d i L γf) $$ [HD]
  · iExactEq HD; rfl
  iunfold memberRowsD at Hrows
  icases Hrows with ⟨-, %hrow, -⟩
  have hloc : c.γ.snapLoc (memberIdD d i) = some (memberDataNU c d bl i).γsd := by
    obtain ⟨γs, h⟩ := hrow.1
    change c.γ.snapLoc (memberIdD d i) = some γs at h
    change c.γ.snapLoc (memberIdD d i) = some ((c.γ.snapLoc (memberIdD d i)).getD 0)
    rw [h]; rfl
  letI : MemStorReg etcdDistGF := ⟨r⟩
  let R := member c d bl i (pinInputs a)
  let W := seamWI c d bl i L cfg
  let C := memberDataNU c d bl i
  let DMs := fun L' : GooseLocalGS etcdDistGF =>
    restartDMBSel C (image c d bl) sameImage (codeLbStar c d i (pinInputs a)) c.γ L'
  let γ := { c.γ with reg := r }
  let Cw := catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)
  let WOc := catchUpRecord Cw
  let CU := fun (w : WalAbs) (j : w64) => catchUpCommitGe w (uint.nat j) ∧ γ.cl.bootLen ≤ (walLastRead w).commit
  obtain ⟨M, hTouchM, hSnap⟩ := restart_data_prefix c d bl i a L cfg hc
  let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
    dataStoreB C (image c d bl) sameImage L g γd γf (codeLbStar c d i (pinInputs a) L γf) ∗ □ bootClosed g.γb ∗
    ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
    (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ snapHB C L g ss)
  have hBootRt := restart_backend_Rt c d bl i a L cfg r ht hb hc hso (hOpenCertRt L)
  have hBoot := dataR.bootstrapBackend.specRtQ_to_specPrQTM R W (DMs L) cfg γ c.γ.boot.length S true
    (1 : Qp).half.half (memberSelectedQd c d bl i a L) hcfg.2.2.2.2.2.1 hBootRt
  have hH : RestartHypsPrQTM R W (DMs L) WOc CU cfg γ (memberIdD d i) true (1 : Qp).half.half (rtMeta γ.cl)
      (fun ρo γA => srvPrI { ρo.rd with raft := ⟨γ, [], W64 0⟩ } c.γ.boot.length γA.ph.ls)
      (fun ρo Lk => iprop(⌜∃ lw γl, Lk = writerLink (srvLink γ lw) { ρo.rd with raft := ⟨γ, [], W64 0⟩ } c.γ.boot.length γl⌝))
      (fun ρo γA P Hk =>
        (⊢ iprop(□ (∀ (S : backend.Data) (mm : MetaCI), ⌜metaIs S mm⌝ -∗
          □ ilCertI { ρo.rd with raft := ⟨γ, [], W64 0⟩ } c.γ.boot.length (uint.nat γA.m0.1) (backend.rbData P S) mm.1 -∗ □ Hk S))) ∧
        (⊢ iprop(□ (∀ (st1 st' : backend.BSess), ⌜hookLastStep st1 st'⌝ -∗ □ Hk st1.S -∗ □ Hk st'.S))))
      (memberSelectedQd c d bl i a L) :=
    ⟨restart_wal_exist c d bl i (pinInputs a) L cfg hc,
     restart_wal_unsaved c d bl i (pinInputs a) L cfg hc,
     restart_wal_dirW c d bl i (pinInputs a) L cfg hc,
     restart_wal_open c d bl i (pinInputs a) L cfg hc,
     restart_toC c d bl i L cfg (pinInputs a) rfl,
     restart_rows c d bl i L cfg hbl,
     ⟨M, S, restart_touch c d bl i a L cfg hc M hTouchM, hSnap, hBoot⟩,
     restartDMBSel_memberWritable c d bl i a L cfg hc,
     restartDMBSel_snapDir c d bl i a L cfg r hc hloc⟩
  let PrR := fun (L : GooseLocalGS etcdDistGF) γw => seamPr c d bl i L γw γf
  let QoR := fun (L : GooseLocalGS etcdDistGF) γw => seamQo L γw γf
  let SdR : GooseLocalGS etcdDistGF → GName → w64 → IProp etcdDistGF := fun L γf =>
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf
  let HnR : GooseLocalGS etcdDistGF → GName → IProp etcdDistGF := fun _ γf => floorNz γf
  have hLb : seamLbStar c d i L γf = codeLbStar c d i (pinInputs a) L γf := by
    funext j; simp only [seamLbStar, codeLbStar, walLbN, pinInputs]
  have hPb : (seams G π bl c d i L γw γd γf).Pb =
      (KSwalk R W DMs PrR QoR (seamQs d i) SdR HnR cfg γ (memberIdD d i) L γw γd γf).Pb := by
    rw [seams_walk c d bl i π (pinInputs a) rfl L γw γd γf r cfg hc.1]; rfl
  have hEb : (seams G π bl c d i L γw γd γf).Eb =
      (KSwalk R W DMs PrR QoR (seamQs d i) SdR HnR cfg γ (memberIdD d i) L γw γd γf).Eb := by
    rw [seams_walk c d bl i π (pinInputs a) rfl L γw γd γf r cfg hc.1]; rfl
  have hQb : ∀ γA : ApplyNames, (memberSelectedSeam c d bl i π a L γw γd γf γA).Qb =
      (KSwalk R W (fun L' => { (DMs L') with Qd := memberSelectedQd c d bl i a L γA }) PrR QoR (seamQs d i) SdR HnR
        cfg γ (memberIdD d i) L γw γd γf).Qb := by
    intro γA
    rw [memberSelected_walk c d bl i π a L γw γd γf r γA cfg hc.1]
    simp only [KSwalk, DMs, seamDM, restartDMB, restartDMBSel, hLb]
    rfl
  have hCU := walCatchUpCUG_linked R W Cw WOc cfg γ (restart_catch_laws c d bl i L cfg (pinInputs a))
  ihave Hboot := restartWalk_imgSelRt_of_hyps R W DMs WOc CU catchUpRelR c d bl i Hd hs cfg U r ρ γw γd γf hcfg hpok
    PrR QoR (seamQs d i) SdR HnR L hL ht (iprop(True))
    walkR.callees_linked bootstrappedCluster.wp_FinalizePr (memberSelectedQd c d bl i a L) hH hCU
    $$ [$Hpkg $Hrf]
  · iExactEq Hrcpt; rw [hLat]
  iexists γw, γd, γf, r, ρ, (iprop(True) : IProp etcdDistGF)
  isplit
  · ipureintro
    exact ⟨hk.1, hk.2.1, fun γA s j => ⟨memberSelected_mono c d bl i π a L γw γd γf γA s j,
        memberSelected_rm c d bl i π a L γw γd γf γA s j,
        memberSelected_memOkSI c d bl i π a L γw γd γf γA s j⟩,
      fun γA => memberSelected_bind c d bl i π a L γw γd γf γA _ hc.1,
      seams_cb c d bl i π L γw γd γf, seams_hn c d bl i π L γw γd γf,
      seams_mem c d bl i π L γw γd γf r hrow.1⟩
  iframe Hrf Hreg
  isplitl [Hboot]
  · iExactEq Hboot
    exact bootContractRCQ_congrTM hPb.symm hEb.symm (fun γA => (hQb γA).symm)
  isplitr
  · ipureintro; trivial
  isplitr [Hfacts]
  swap
  · iExactEq Hfacts; rfl
  simp only [seams]
  isplitl [HW]
  · iexact HW
  isplitl [HD]
  · iExactEq HD; rfl
  isplitl [Hsd]
  · dsimp only [seamWI]
    isplitl [Hsd]
    · iExactEq Hsd; rfl
    · iExactEq Hfl; rfl
  isplitr
  · iapply memStorCells_empty
  iexact Hrl

/-- I-W, I-F, I-B, I-S, I-R, I-CU. **End-to-end saved-CI selected restart `NewServer` law**:
connects `restart_linkedSelRt` (from ONLY `openCertBRRt`) + `coreSelRt` + `hns` into
`Robust.MemberDiskI.newServer.law`, exposing `hBuiltSelRt : builtR.selLawRt` as the exact downstream
boundary to `Start`/`run` + `applySnapshot` + `WriterStageLinked`. -/
theorem newServer_law_imageSelRt_linked [HasExt reflectExt] (a : Inputs) (Hd : d.WellFormed)
    (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d)
    (hs : Robust.MemberDiskI.StartOk c d bl)
    (hns : ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf r : GName),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      NodeStartSpecRK (GF := etcdDistGF) { c.γ with reg := r } (memberIdD d i)
        (seams G π bl c d i L γw γd γf).Sd (seams G π bl c d i L γw γd γf).Pr
        (seams G π bl c d i L γw γd γf).Qo)
    (hOpenCertRt : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ⊢ openCertBRRt (memberDataNU c d bl i) L)
    (hBuiltSelRt : builtR.selLawRt (member c d bl i (pinInputs a)) (seams G π bl c d i)
      (fun γA L γw γd γf => memberSelectedSeam c d bl i π a L γw γd γf γA) (memberSelInst c d bl i))
    -- (#99 walx, 2026-12-19) the corruption checks (`newServer_law_image*`'s `hCC`, `hPeers`, `hStore`)
    (hCC : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptChecks.law (GF := etcdDistGF))
    (hPeers : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ U : w64 → Option (List GoString), (∀ k us, U k = some us → us = dirD d k) →
        ⊢ hkvPeersOk U (CorruptionCheck.hkvMemberAns (GF := etcdDistGF) ⟨c.γ, [], W64 0⟩ c.γk))
    (hStore : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ (E : apply.AEnv etcdDistGF) (γr : ReadNames), v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk γr →
        ⊢ ∀ h : GoInterface, mvcc.api.hashStoreOk (GF := etcdDistGF) E.γ h -∗
          CorruptionCheck.storageHashOk ⟨c.γ, [], W64 0⟩ c.γk γr (mvcc.api.mvccReaders E.γ 1) h)
    (hFresh : newServerFresh.law (ImgR.IB (member c d bl i (pinInputs a))) c d bl i) :
    Robust.MemberDiskI.newServer.law (ImgR.IB (member c d bl i (pinInputs a))) c d bl i :=
  newServer_law_imageSelRt (member c d bl i (pinInputs a)) (seams G π bl c d i) c d bl i
    Hd Hcls hb Henv hs mvcc.api.mvccApi_names_nonempty_law_holds
    (fun L => coreSelRt L) hns
    (fun γA L γw γd γf => memberSelectedSeam c d bl i π a L γw γd γf γA)
    (memberSelInst c d bl i)
    (restart_linkedSelRt c d bl i a Hd hs hb Henv.disk.2 hOpenCertRt)
    hBuiltSelRt
    (by exact ⟨rfl, rfl⟩)
    (facadeL_cfgOk c d bl i (image c d bl) ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (W64 0) (extra c d bl i (pinInputs a)))
    (fun L cfg hc => restart_wal_exist c d bl i (pinInputs a) L cfg hc)
    hCC hPeers hStore hFresh

/-- I-M. **`ImgR.Hyps` at the saved-CI selected restart path** (twin of `RestartWalkSelLinked.hypsSelW`
consuming ONLY `openCertBRRt` instead of `openCertBRSel`, exposing `hBuiltSelRt : builtR.selLawRt`
as the exact downstream `Start`/`run`/`applySnapshot` boundary). -/
theorem hypsSelRtW [HasExt reflectExt] (a : Inputs) (hKS : a.seams = seams G π bl c d i) (Hd : d.WellFormed)
    (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (he : EtcdEnv d)
    (hs : Robust.MemberDiskI.StartOk c d bl)
    (h : StoreLaws (member c d bl i (pinInputs a)))
    (hns : ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf r : GName),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      NodeStartSpecRK (GF := etcdDistGF) { c.γ with reg := r } (memberIdD d i)
        ((pinInputs a).seams L γw γd γf).Sd ((pinInputs a).seams L γw γd γf).Pr
        ((pinInputs a).seams L γw γd γf).Qo)
    (hOpenCertRt : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ⊢ openCertBRRt (memberDataNU c d bl i) L)
    (hBuiltSelRt : builtR.selLawRt (member c d bl i (pinInputs a)) (seams G π bl c d i)
      (fun γA L γw γd γf => memberSelectedSeam c d bl i π a L γw γd γf γA) (memberSelInst c d bl i))
    -- (#99 walx, 2026-12-19) the corruption checks (`newServer_law_image*`'s `hCC`, `hPeers`, `hStore`)
    (hCC : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptChecks.law (GF := etcdDistGF))
    (hPeers : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ U : w64 → Option (List GoString), (∀ k us, U k = some us → us = dirD d k) →
        ⊢ hkvPeersOk U (CorruptionCheck.hkvMemberAns (GF := etcdDistGF) ⟨c.γ, [], W64 0⟩ c.γk))
    (hStore : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ (E : apply.AEnv etcdDistGF) (γr : ReadNames), v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk γr →
        ⊢ ∀ h : GoInterface, mvcc.api.hashStoreOk (GF := etcdDistGF) E.γ h -∗
          CorruptionCheck.storageHashOk ⟨c.γ, [], W64 0⟩ c.γk γr (mvcc.api.mvccReaders E.γ 1) h)
    (hf : newServerFresh.law (ImgR.IB (member c d bl i (pinInputs a))) c d bl i)
    (hst : Robust.MemberDiskI.start.law (ImgR.IB (member c d bl i (pinInputs a))) c d bl i)
    (hcU : crashCoreUF.law (GF := etcdDistGF)) (hcR : crashCoreRF.law (GF := etcdDistGF)) :
    ImgR.Hyps (member c d bl i (pinInputs a)) c d bl i where
  specs := specs c d bl i (pinInputs a) h
  cmp := skelK_Clb_cmp (memberClD c d bl).γ.cl
  rel := fun x m hm => ⟨rsOf x.σ, dataOf x.D, hm⟩
  fr := fresh c d bl i (pinInputs a) Hd Hcls.1 hb h hcU hcR
  newServer := newServer_law_imageSelRt_linked c d bl i a Hd Hcls hb he hs
    (fun L γw γd γf r => by
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      have h' := hns L γw γd γf r
      change NodeStartSpecRK { c.γ with reg := r } (memberIdD d i)
        (a.seams L γw γd γf).Sd (a.seams L γw γd γf).Pr (a.seams L γw γd γf).Qo at h'
      rwa [hKS] at h')
    hOpenCertRt hBuiltSelRt hCC hPeers hStore hf
  start := hst

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel

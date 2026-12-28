/- From a member disk image to the guarded bootstrap contract and the
   corresponding NewServer ticket. Start consumes the ticket separately. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartDeploymentPreLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseBootCfgLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartTicketUseLinked

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000

noncomputable section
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

abbrev withBootDf (L : GooseLocalGS etcdDistGF) (γf : GName) (dd : GoString)
    (T : RestartSeam etcdDistGF) : RestartSeam etcdDistGF :=
  { T with Qb := fun B I h σ Hs idx A D =>
      iprop(bootDf L γf dd ∗ T.Qb B I h σ Hs idx A D) }

abbrev imgRestartPreH.law (R : ImgR etcdDistGF) (KS : RestartSeams etcdDistGF)
    (c : ClusterNames) (d : Deployment) (i : Nat)
    (tickets : ApplyNames → GName → RestartSeams etcdDistGF)
    (Inst : ApplyNames → GName → SelInstG (GF := etcdDistGF)) (lm : lease.Mode) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (x : Robust.DiskImage) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (E : CoPset),
    L.goose_go_local_context = lctx →
    @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (↑walStoreRN : CoPset) ⊆ E → (↑idClusterN : CoPset) ⊆ E →
    idPfxOk (idPfxOf (W16 (uint.Z (memberIdD d i)))) →
    R.cfgOk cfg →
    restartWalkCfg c.γ (memberIdD d i) cfg U →
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      etcdstart.clusterFacts c.γ c.γk c.issued c.cnt c.wn c.fs c.gen ∗ codeImg R L (.image x) ⊢
    |={E}=> ∃ (γw γd γf : GName) (r : GName) (ρo : ReqNames) (Rf : IProp etcdDistGF),
      ⌜kvCongr ρo.rd.kv c.γk ∧ ρo.ids.gen = c.γk.ids.gen ∧ ρo.rd.kv.hist = c.γk.hist ∧
        (∀ (γA : ApplyNames) (ρw : GName) (s : Loc) (c0 : Nat),
          SrvLent.startOkI (Inst γA ρw L γw γd γf) (((KS L γw γd γf).withTickets (tickets γA ρw L γw γd γf)).modeAt s c0)) ∧
        (∀ γA ρw, RestartSeam.bind.law ((KS L γw γd γf).withTickets (tickets γA ρw L γw γd γf)) cfg.DataDir') ∧ RestartSeam.cb.law (KS L γw γd γf) ∧
        RestartSeam.hn.law (KS L γw γd γf) ∧
        (∀ (s : Loc) (γr : ReadNames) (c0 : Nat), γr.raft.raft = { c.γ with reg := r } →
          (KS L γw γd γf).Mem s γr (memberIdD d i) c0)⌝ ∗
      etcdstart.memberRestartFacts { c.γ with reg := r } ρo (memberIdD d i) (au := d.cfg.auth) (lm := lm) ∗
      (letI : MemStorReg etcdDistGF := ⟨r⟩; memStorRegAuth (∅ : GMap Loc MemStorNamesRec)) ∗
      bootContractRCQPreH (KS L γw γd γf) Rf cfg U { c.γ with reg := r } (memberIdD d i) (2 ^ 48 - 1) (dirD d)
        ρo c.γ.boot.length (fun γA ρw =>
          withBootDf L γf (memberDataDir (memberNameD d i)) (tickets γA ρw L γw γd γf)) ∗
      Rf ∗ (KS L γw γd γf).Pb ∗
        ∀ γA : ApplyNames, ∀ ρw : GName, restartFactsLaw ((KS L γw γd γf).withTickets (tickets γA ρw L γw γd γf))
          cfg { c.γ with reg := r } (memberIdD d i)

/-- `imgRestartPreH.law` at one machine `L`, with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`;
p2-su-err), for any URLs, initial cluster and token in the configuration (`restartCfgOk`, p2-su-mlaw). -/
abbrev imgRestartPreH.lawErr (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) (Er : GoInterface → IProp etcdDistGF) (L : GooseLocalGS etcdDistGF) (R : ImgR etcdDistGF) (KS : RestartSeams etcdDistGF)
    (c : ClusterNames) (d : Deployment) (i : Nat)
    (tickets : ApplyNames → GName → RestartSeams etcdDistGF)
    (Inst : ApplyNames → GName → SelInstG (GF := etcdDistGF)) (lm : lease.Mode) : Prop :=
  ∀ (x : Robust.DiskImage) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (E : CoPset),
    L.goose_go_local_context = lctx →
    @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (↑walStoreRN : CoPset) ⊆ E → (↑idClusterN : CoPset) ⊆ E →
    idPfxOk (idPfxOf (W16 (uint.Z (memberIdD d i)))) →
    R.cfgOk cfg →
    restartCfgOk cfg → T cfg.PeerTLSInfo' →
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      etcdstart.clusterFacts c.γ c.γk c.issued c.cnt c.wn c.fs c.gen ∗ codeImg R L (.image x) ⊢
    |={E}=> ∃ (γw γd γf : GName) (r : GName) (ρo : ReqNames) (Rf : IProp etcdDistGF),
      ⌜kvCongr ρo.rd.kv c.γk ∧ ρo.ids.gen = c.γk.ids.gen ∧ ρo.rd.kv.hist = c.γk.hist ∧
        (∀ (γA : ApplyNames) (ρw : GName) (s : Loc) (c0 : Nat),
          SrvLent.startOkI (Inst γA ρw L γw γd γf) (((KS L γw γd γf).withTickets (tickets γA ρw L γw γd γf)).modeAt s c0)) ∧
        (∀ γA ρw, RestartSeam.bind.law ((KS L γw γd γf).withTickets (tickets γA ρw L γw γd γf)) cfg.DataDir') ∧ RestartSeam.cb.law (KS L γw γd γf) ∧
        RestartSeam.hn.law (KS L γw γd γf) ∧
        (∀ (s : Loc) (γr : ReadNames) (c0 : Nat), γr.raft.raft = { c.γ with reg := r } →
          (KS L γw γd γf).Mem s γr (memberIdD d i) c0)⌝ ∗
      etcdstart.memberRestartFacts { c.γ with reg := r } ρo (memberIdD d i) (au := d.cfg.auth) (lm := lm) ∗
      (letI : MemStorReg etcdDistGF := ⟨r⟩; memStorRegAuth (∅ : GMap Loc MemStorNamesRec)) ∗
      bootContractRCQPreHErr Er (KS L γw γd γf) Rf cfg { c.γ with reg := r } (memberIdD d i) (2 ^ 48 - 1) (dirD d)
        ρo c.γ.boot.length (fun γA ρw =>
          withBootDf L γf (memberDataDir (memberNameD d i)) (tickets γA ρw L γw γd γf)) ∗
      Rf ∗ (KS L γw γd γf).Pb ∗
        ∀ γA : ApplyNames, ∀ ρw : GName, restartFactsLaw ((KS L γw γd γf).withTickets (tickets γA ρw L γw γd γf))
          cfg { c.γ with reg := r } (memberIdD d i)

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
open WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

variable [π : NetProtoGS]

set_option maxHeartbeats 3200000 in
/-- `restart_linkedPreH_lx` for any predicate of the error (p2-su-err). -/
theorem restart_linkedPreH_lxErr (Ew : GoInterface → IProp etcdDistGF) [hPE : ∀ e, Persistent (Ew e)] (Er : GoInterface → IProp etcdDistGF) (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) (L : GooseLocalGS etcdDistGF)
    [hA : ErrAny (hG := ⟨G, atCtx L⟩) Er] (a : Inputs) {lm : lease.Mode} (Hd : d.WellFormed) (hs : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm)
    (hlx : leaseModeOk d lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (hso : storage.snapOpensOk)
    (hC : ∀ r : GName, letI : MemStorReg etcdDistGF := ⟨r⟩; walkR.calleesErr T Ew Er (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hFin : finalizePreHSpecErr Er (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hT : fileutil.TouchDirAll.specErr Ew (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hWrite : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.specErr Ew (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS etcdDistGF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.specErr Er (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) walSrvMr)
    (hVal : schema.Validate.specErr Er (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) :
    imgRestartPreH.lawErr T Er L (member c d bl i (pinInputs a)) (seams G π bl c d i) c d i
      (fun γA ρw L γw γd γf => memberRestartSeam c d bl i π a L γw γd γf γA ρw) (memberRestartInst c d bl i) lm := by
  intro x cfg E hL ht
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro hW hI hpok hc hcfg HT
  haveI : ∀ γw γd, Persistent (memberReceipt (member c d bl i (pinInputs a)) L γw γd) := fun _ _ => by
    unfold memberReceipt memberInvU snapAvailR; infer_instance
  have hLat : atCtx L = L := by
    cases L; simp only [atCtx] at hL ⊢; subst hL; rfl
  iintro ⟨#Hpkg, #Hcf, Hcode⟩
  have hm : c.γk.lm = lm := hs.1.2.2.2.2.2.2.2.2.1
  have hrun := lease.bootCfg_run (leaseBootCfg_at_lx (GF := etcdDistGF) Hd hlx rfl rfl ht)
  imod (restart_identity c d bl i (pinInputs a) L x E hs hI hpok (fun h => hprefix (hm.trans h)) hrun) $$ [$Hcf $Hcode] with
    ⟨%γw, %γd, %γf, %r, %ρ, %hk, #Hrf, Hreg, HW, HD, HR, #Hrcpt⟩
  imodintro
  iunfold etcdstart.clusterFacts at Hcf
  icases Hcf with ⟨#Hrl, -⟩
  ihave %hbl := srvRaftLogInv_bootLen_pos ⟨c.γ, [], W64 0⟩ $$ Hrl
  ihave HW' : codeW c d bl i L γw γf $$ [HW]
  · iExactEq HW; rfl
  ihave ⟨HW, Hfacts⟩ := memberRestart_facts c d bl i π a L γw γd γf r x cfg hc.1 $$ [$HR $HW' $Hrcpt]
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
  have hH := restartHypsPreH_memberErr c d bl i Ew Er a L cfg r ht hb hc hso hbl hloc hT hWrite hVSE hVal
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
  have hQb : ∀ (γA : ApplyNames) (ρw : GName), (memberRestartSeam c d bl i π a L γw γd γf γA ρw).Qb =
      (KSwalk R W (fun L' => { (DMs L') with Qd := memberSelectedRestartQd c d bl i a L ρw γA }) PrR QoR (seamQs d i) SdR HnR
        cfg γ (memberIdD d i) L γw γd γf).Qb := by
    intro γA ρw
    rw [memberRestart_walk c d bl i π a L γw γd γf r γA ρw cfg hc.1]
    simp only [KSwalk, DMs, seamDM, restartDMB, restartDMBSel, hLb]
    rfl
  have hCU := walCatchUpCUG_linked R W Cw WOc cfg γ (restart_catch_laws c d bl i L cfg (pinInputs a))
  ihave Hboot := restartWalk_deploymentPreHErr Ew Er T R W DMs WOc CU catchUpRelR c d bl i Hd hs cfg r ρ γw γd γf hcfg HT hpok
    PrR QoR (seamQs d i) SdR HnR L hL ht (iprop(True))
    (hC r) hFin (memberSelectedRestartQdDf c d bl i a L) hH hCU
    $$ [$Hpkg $Hrf]
  · iExactEq Hrcpt; rw [hLat]
  iexists γw, γd, γf, r, ρ, (iprop(True) : IProp etcdDistGF)
  isplit
  · ipureintro
    exact ⟨hk.1, hk.2.1, hk.2.2,
      fun γA ρw s j => ⟨memberRestart_mono c d bl i π a L γw γd γf γA ρw s j,
        memberRestart_rm c d bl i π a L γw γd γf γA ρw s j,
        memberRestart_memOkSI c d bl i π a L γw γd γf γA ρw s j⟩,
      fun γA ρw => memberRestart_bind c d bl i π a L γw γd γf γA ρw _ hc.1,
      seams_cb c d bl i π L γw γd γf, seams_hn c d bl i π L γw γd γf,
      seams_mem c d bl i π L γw γd γf r hrow.1⟩
  iframe Hrf Hreg
  isplitl [Hboot]
  · iapply (bootContractRCQPreHErr_map Er hPb.symm hEb.symm ?_) $$ Hboot
    intro γA ρw B I h σ Hs idx A D
    dsimp only [withBootDf]
    rw [hQb γA ρw]
    simp only [KSwalk, memberSelectedRestartQdDf, selectedRestartQdDf]
    iintro ⟨Hp, HL, HW, ⟨Hdf, HQ⟩, Hmem, Hsd⟩
    isplitl [Hdf]
    · iExactEq Hdf; rfl
    iframe Hp HL HW
    isplitl [HQ]
    · iExactEq HQ; rfl
    iframe Hmem Hsd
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

theorem restart_linkedPreH_lx (a : Inputs) {lm : lease.Mode} (Hd : d.WellFormed) (hs : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm)
    (hlx : leaseModeOk d lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (hso : storage.snapOpensOk) :
    imgRestartPreH.law (member c d bl i (pinInputs a)) (seams G π bl c d i) c d i
      (fun γA ρw L γw γd γf => memberRestartSeam c d bl i π a L γw γd γf γA ρw) (memberRestartInst c d bl i) lm := by
  intro L x cfg U E hL ht hW hI hpok hc hcfg
  have h := restart_linkedPreH_lxErr c d bl i (fmtErrorOk (hG := ⟨G, atCtx L⟩)) errNe (fun _ => True) L a Hd hs hlx hprefix hb hso
    (fun r => by
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      letI : MemStorReg etcdDistGF := ⟨r⟩
      exact (walkR.callees_linked (hG := ⟨G, atCtx L⟩)).toErr)
    (finalizePreH_linked (hG := ⟨G, atCtx L⟩))
    (walfs.fileutil.wp_TouchDirAll (hG := (⟨G, atCtx L⟩ : HeapGS .hasLC etcdDistGF)))
    (by intros; exact walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_IsDirWriteable (hG := ⟨G, atCtx L⟩))
    (by intros; exact wal.ValidSnapshotEntries.specErr_errNe (hG := ⟨G, atCtx L⟩) (srvWalVSE_linked (hG := ⟨G, atCtx L⟩)))
    (schema.Validate.specErr_errNe (hG := ⟨G, atCtx L⟩) (schema.wp_Validate (hG := ⟨G, atCtx L⟩)))
    x cfg E hL ht hW hI hpok hc hcfg.ok trivial
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  refine h.trans (BIFUpdate.mono ?_)
  iintro ⟨%γw, %γd, %γf, %r, %ρo, %Rf, H1, H2, H3, H4, H⟩
  iexists γw, γd, γf, r, ρo, Rf
  iframe H1 H2 H3 H
  iapply bootContractRCQPreH_of_err $$ H4

set_option maxHeartbeats 3200000 in
/-- `restart_linkedPreH_lx` at the deployment's own lease mode. -/
theorem restart_linkedPreH (a : Inputs) {lm : lease.Mode} (Hd : d.WellFormed) (hs : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm)
    (hlm : lmOf d = lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (hso : storage.snapOpensOk) :
    imgRestartPreH.law (member c d bl i (pinInputs a)) (seams G π bl c d i) c d i
      (fun γA ρw L γw γd γf => memberRestartSeam c d bl i π a L γw γd γf γA ρw) (memberRestartInst c d bl i) lm :=
  restart_linkedPreH_lx c d bl i a Hd hs (Or.inr hlm) hprefix hb hso

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel

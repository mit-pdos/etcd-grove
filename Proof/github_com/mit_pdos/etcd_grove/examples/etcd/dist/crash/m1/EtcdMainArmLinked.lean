/-
**etcd's own main as the second arm of the crash theorems' member** (mainarm, 2026-12-28; plan piece J, `notes/real-startup-plan.md` section 5;
Lean-first, no Rocq counterpart).

`server.MainDeploymentLogger` runs each member either by `MainLogger` or by `EtcdMain` (`examples/etcd/dist/server/server.go`, the random choice of
`p2-realmain` `3ea5e612447`). Theorem A (`crash/robust/ThmA.lean`) takes the second arm as `Robust.EtcdMainArm`; here it is built at the crash theorems'
member `Stage1.memberI` (`Stage1.etcdMainArm_of`):

* `start` and `crash` are `Robust.memberGenL_startE` and `Robust.memberGenL_crash` (`DirLend.lean`), as in `Stage1.etcdMain_boot`;
* `call` is `server.EtcdMain`'s proof (the wrapper's checks, `Args`, then etcd's `main`) over `Stage1.etcdMain_run`, the run part of
  `Stage1.etcdMain_linked` (p2-mainfold), from what `memberGenL_startE` left (`Stage1.mainBooted`) and the rows theorem A has at the call
  (`Robust.EtcdMainArm.call.law`: the package state at `pkgInitOff grpcFixers`, `startBoth`, `embed.metricsRights`).

`etcdmain.MainLaws` is discharged here: (B5) nobody sends SIGINT or SIGTERM (`os.signal.NotifyQuiet.spec quietSigs`, from the trust-boundary
axiom `os.signal.Notify.implOkQuietSigs`: an assumption for now), (B6) `NOTIFY_SOCKET` is unset (the wrapper's check `notifySocketSet`). The
default log level and rafthttp's timeouts are inside `etcdMain_run` (step 24's `etcdmain.level_row`, `transport.NewTimeoutTransport`).

`Stage1.distMainArm_law_holds` gives the arm at every member of a deployment without Maintenance clients (no KV floor, `memberAddrD`).

A member with a health address never runs etcd's `main` (`MainDeploymentLogger` runs `MainLogger` there; zeldovich, 2026-12-28: etcd's `main`
would serve `/health` only beside `/metrics`, whose handler is not specified), so the arm's call is at a configuration with none
(`EtcdMainArm.call.law`), and `etcdMain_run` runs `main` without `--listen-metrics-urls`.

Linking tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.EtcdMainLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.EtcdMainStartLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.EtcdMainArm
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.DirLend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.EtcdMain
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.etcdEnvSet
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.proxyEnvSet
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.inCluster
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.notifySocketSet
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Args
public import Proof.strconv.FormatBool
public import Proof.strconv.FormatInt
public import Proof.strconv.FormatUint
public import Perennial.Proof.time.Link
public import Proof.os.signal.Notify
public import Proof.os.EnvironLinked
public import Proof.os.GetenvLinked
public import Perennial.Proof.strings.HasPrefix
public import Perennial.Proof.internal.stringslite.HasPrefix

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000

noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Net

namespace etcd_dist.server
section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]

theorem etcdEnvSet.wp_linked : etcdEnvSet.spec (GF := GF) (hG := hG) :=
  etcdEnvSet.wp_proof os.Environ.wp_linked (_root_.Perennial.strings.HasPrefix.wp_proof _root_.Perennial.internal.stringslite.HasPrefix.wp_proof)

theorem Args.wp_linked : Args.spec (GF := GF) (hG := hG) :=
  Args.wp_proof strconv.FormatBool.wp_proof strconv.FormatInt.wp_proof strconv.FormatUint.wp_proof _root_.Perennial.time.Duration.wp_String
    _root_.Perennial.strings.wp_Join

/-- `EtcdMain(c)`, linked but for etcd's `main` (`hMain`). -/
theorem EtcdMain.wp_linked (Q : IProp GF) (c : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (ps : List github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Peer)
    (hMain : mainRuns (hG := hG) Q c ps) :
    EtcdMain.spec (GF := GF) (hG := hG) Q c ps :=
  EtcdMain.wp_proof Q c ps (proxyEnvSet.wp_proof os.Getenv.wp_linked) etcdEnvSet.wp_linked (notifySocketSet.wp_proof os.Getenv.wp_linked)
    inCluster.wp_proof Args.wp_linked hMain

end linked
end etcd_dist.server

namespace etcd_dist.Skel
open Iris.ProofMode Iris.ProgramLogic Robustness go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [go.BasicIntoValInj]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [main_sem : go_etcd_io.etcd.server.v3.etcdmain.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]
variable [π : NetProtoGS] (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- **What a crash takes back of the second arm**: the cluster's facts, the generation slot of `Robust.memberGenL_startE` and its handler token. -/
def Stage1.armKeep (Hd : d.WellFormed) (hS : (Stage1.realRGuarded (G := G) d π bl c i).Specs) (L : GooseLocalGS etcdDistGF)
    (w : GName × GName × GName × MemberDur × (Stage1.dirLend c d bl i hS Hd).Win) : IProp etcdDistGF :=
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(etcdstart.clusterFacts (memberClD c d bl).γ (memberClD c d bl).γk (memberClD c d bl).issued (memberClD c d bl).cnt (memberClD c d bl).wn
      (memberClD c d bl).fs (memberClD c d bl).gen ∗
    Robust.memberGenSlotL (Stage1.dirLend c d bl i hS Hd) w.1 w.2.1 L w.2.2.2.2 w.2.2.1 w.2.2.2.1 ∗ token (GF := etcdDistGF) w.1)

/-- **What etcd's `main` runs on**: the cluster's facts, the machine's directories, the member's data directory and the slot's run. -/
def Stage1.armRun (Hd : d.WellFormed) (hS : (Stage1.realRGuarded (G := G) d π bl c i).Specs) (L : GooseLocalGS etcdDistGF)
    (w : GName × GName × GName × MemberDur × (Stage1.dirLend c d bl i hS Hd).Win) : IProp etcdDistGF :=
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(etcdstart.clusterFacts (memberClD c d bl).γ (memberClD c d bl).γk (memberClD c d bl).issued (memberClD c d bl).cnt (memberClD c d bl).wn
      (memberClD c d bl).fs (memberClD c d bl).gen ∗
    ∃ (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir), ⌜D.hasProxy = false⌝ ∗ Fs.osInv ∗ Fs.osSharedInv R ∗
      D.own R (memberDataDir (memberNameD d i)) qc ∗ Robust.memberLentRun (Stage1.dirLend c d bl i hS Hd) L qc D w.2.1 w.2.2.1 w.2.2.2.1)

/-- **The second arm at the crash theorems' member** (see the file header), at the member's KV floor `g`, for clients that call the table `Svc`
(`hS`: the member serves it; `hAddr`: its address fact has its client address serving it). `actual` is the deployment that runs (the members of `d`,
the client plan of the input). -/
noncomputable def Stage1.etcdMainArm_of (actual : Deployment) (Addr : IProp etcdDistGF) [Persistent Addr]
    {lm : lease.Mode} (hp : Stage1.MainPremises c d bl i lm)
    (g : Option GName) (backup : Bool) (Svc : GrpcSvc etcdDistGF)
    (hS : ∀ L : GooseLocalGS etcdDistGF, @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads → Stage1.ServedAs c d i g backup Svc L)
    (hAddr : Addr ⊢ ∃ σ : NetSlotGS, grpcAddrAt (Gg := G) (π := π) (σ := σ) (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client Svc) :
    Robust.EtcdMainArm (Stage1.memberI c d bl i) c d actual bl i g Addr := by
  have hcrash := (Stage1.liveLaws c d bl i iprop(True) hp.wf hp.cret hp.steps hp.env hp.mode hp.leasePrefix hp.start hp.fips
    (fun L => CorruptionCheck.corruptLinks_law_holds (hG := ⟨G, atCtx L⟩)) (server.needPub lm none) false).crash
  have hSp := Stage1.memberSpecs c d bl i hp.wf hp.cret hp.steps hp.env hp.mode hp.leasePrefix hp.start hp.fips
  have Hd := hp.wf
  refine
    { W := GName × GName × GName × MemberDur × (Stage1.dirLend c d bl i hSp Hd).Win
      keep := Stage1.armKeep c d bl i Hd hSp
      run := Stage1.armRun c d bl i Hd hSp
      start := ?_
      crash := ?_
      call := ?_ }
  · intro L E
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    iintro H
    imod Robust.memberGenL_startE (Stage1.dirLend c d bl i hSp Hd) L E $$ H with
      ⟨#Hcf, %γh, %γb, %γm, %ds, %x, %R, %qc, %D, %hD, #Hos, #Hsi, HD, Hrun, #Hslot, Htkh⟩
    imodintro
    iexists (γh, γb, γm, ds, x)
    iunfold Stage1.armKeep
    iunfold Stage1.armRun
    isplitl [Htkh]
    · iframe Hcf Hslot Htkh
    · iframe Hcf
      iexists R, qc, D
      iframe Hos Hsi HD Hrun
      ipureintro; exact hD
  · intro L L' V' w hL hL'
    iintro Hk Hlc Hcr Hrest Hic Hosi
    iunfold Stage1.armKeep at Hk
    icases Hk with ⟨#Hcf, #Hslot, Htkh⟩
    iapply (Robust.memberGenL_crash (Stage1.dirLend c d bl i hSp Hd) hcrash L L' V' hL hL' w.1 w.2.1 w.2.2.1 w.2.2.2.2 w.2.2.2.1) $$
      Hcf Hslot Htkh Hlc Hcr Hrest Hic Hosi
  · intro L w cv high tbl σ0 Hwf hHealth hL ht
    obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
    simp only at hL
    subst lc
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩
    have hSv := hS ⟨fl, lctx, nh, gs, th, cr⟩ ht
    let core := { cv with Auth' := d.cfg.auth }
    iintro %Φ ⟨#Hpk, Htok, #Hcfga, #Hcfg, Hown, #Hdf, #Hhigh, #Hcap, Hsp, Hstart, Hmet, Hrun⟩ HΦ
    ihave %hcv : ⌜∃ m : Member, d.members[i]? = some m ∧ core = configOf d m core.Cluster'⌝ $$ []
    · iunfold configRepr at Hcfg
      icases Hcfg with ⟨%m, %h, -⟩
      ipureintro; exact ⟨m, h⟩
    obtain ⟨m, hm, hcv⟩ := hcv
    have hmem : m ∈ d.members := List.mem_of_getElem? hm
    have hok := (configOf_argsOk Hd hmem cv.Cluster').1
    have hcorr : 0 ≤ sint.Z cv.CorruptCheckTime' := by
      have := hok.corrupt; rw [show cv.CorruptCheckTime' = core.CorruptCheckTime' from rfl, hcv]; exact this
    have hretn : cv.CompactorMode' = go!"periodic" → 0 ≤ sint.Z cv.Retention' := by
      intro _
      have := (configOf_argsOk Hd hmem cv.Cluster').2
      rw [show cv.Retention' = core.Retention' from rfl, hcv]; exact this
    have hcl : core.Client' = (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client := by
      rw [List.getD_eq_getElem?_getD, hm, hcv]; rfl
    ihave #Hmain : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain $$ []
    · iPkgInit
    -- what the run part takes of the boot (`Stage1.mainBooted`): the slot's run, with its names chosen at the start
    iunfold Stage1.armRun at Hrun
    icases Hrun with ⟨#Hcf, %R, %qc, %D, %hD, #Hos, #Hsi, HD, Hrun⟩
    ihave Hb : Stage1.mainBooted hp (⟨fl, lctx, nh, gs, th, cr⟩ : GooseLocalGS etcdDistGF) $$ [HD Hrun]
    · iunfold Stage1.mainBooted
      isplitr
      · iexact Hcf
      iexists R, qc, D, w.2.1, w.2.2.1, w.2.2.2.1
      iframe HD Hrun
      isplitr
      · ipureintro; exact hD
      isplitr
      · iExactEq Hos; rfl
      iExactEq Hsi; rfl
    -- its client address serves `Svc`
    ihave #Haddr : ∃ σ : NetSlotGS, grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) core.Client' Svc $$ []
    · rw [hcl]
      iapply hAddr
      iunfold memberDistFacts at Hdf
      icases Hdf with ⟨-, #HA, -⟩
      iexact HA
    ihave #Hcl : cv.Cluster' ↦*□ d.members.map peerOf $$ []
    · iunfold configRepr at Hcfg
      icases Hcfg with ⟨%m', -, #Hcl⟩
      iexact Hcl
    have hargs : Stage1.memberFlags d core = mainArgs cv (d.members.map peerOf) := by
      unfold Stage1.memberFlags memberArgCfg
      have : ({ core with Health' := go!"" } : server.Config) = { cv with Auth' := d.cfg.auth } := by
        unfold core; rw [← hHealth]
      rw [this]; rfl
    obtain ⟨Qd, hQd⟩ : ∃ Qd : IProp etcdDistGF, Qd = iprop(
      Stage1.mainBooted hp (⟨fl, lctx, nh, gs, th, cr⟩ : GooseLocalGS etcdDistGF) ∗
      ownInitLb (pkgInitOff grpcFixers tbl) σ0 ∗ threadTok ∗
      (if lm = .revocable then spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)) else iprop(True)) ∗
      startBoth d.cfg.auth g (c.view d.cfg.auth) (memberIdD d i) high ∗ embed.metricsRights (hG := hG) ∗
      (∃ σ : NetSlotGS, grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) core.Client' Svc) ∗
      isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
      isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ∗
      configRepr core d i ∗ memberDistFacts c d bl i Addr ∗ monoListLbOwn (c.view d.cfg.auth).kv.rlog high ∗ authExpiryCap d.cfg.auth c.γk) := ⟨_, rfl⟩
    have hMR : server.mainRuns (hG := hG) Qd cv (d.members.map peerOf) := by
      intro argsSl
      rw [hQd]
      iintro %Ψ ⟨Henvok, #Hargs, HQ⟩ HΨ
      iunfold server.mainEnvOk at Henvok
      icases Henvok with ⟨#Hpx, Hclean, Hns⟩
      iunfold server.etcdEnvClean at Hclean
      icases Hclean with %hclean
      iunfold server.notifySocketClean at Hns
      icases Hns with %hns
      -- B6: `NOTIFY_SOCKET` is unset, as `EtcdMain` checked (`notifySocketSet`).
      have hns' : Fs.fsEnv (L := (⟨fl, lctx, nh, gs, th, cr⟩ : GooseLocalGS etcdDistGF)) go!"NOTIFY_SOCKET" = [] := hns.get
      -- B5: for now we assume no SIGINT/SIGTERM is sent (the trust-boundary axiom `os.signal.Notify.implOkQuietSigs`, through
      -- `os.signal.Notify.wp_proofQuietSigs`); this should be generalized later to support the signals etcd expects to potentially receive.
      have hlaws : etcdmain.MainLaws (GF := etcdDistGF) (hG := hG) Svc := ⟨os.signal.Notify.wp_proofQuietSigs, hns'⟩
      have henv : ∀ n : GoString, go!"ETCD_" <+: n → Fs.fsEnv (L := (⟨fl, lctx, nh, gs, th, cr⟩ : GooseLocalGS etcdDistGF)) n = [] := hclean.get
      icases HQ with ⟨Hb, Hown, Htok, Hsp, Hstart, Hmet, #Haddr', #Hpk', #Hmain', #Hcfg', #Hdf', #Hhigh', #Hcap'⟩
      ihave Hwp := Stage1.etcdMain_run c d bl i Addr hp (⟨fl, lctx, nh, gs, th, cr⟩ : GooseLocalGS etcdDistGF) rfl ht g backup Svc hSv core
        go!"etcd" argsSl tbl σ0 high hlaws $$ [Hb Hown Htok Hsp Hstart Hmet]
      · iframe Hb
        iunfold Stage1.mainRows
        iframe Hown Htok Hsp Hstart Hmet Hmain' Hcfg' Hdf' Hhigh' Hcap' Haddr'
        isplitr
        · iunfold Stage1.wrapperGives
          iframe Hpk' Hpx
          ipureintro; exact henv
        rw [hargs]
        iunfold server.argTexts at Hargs
        iexact Hargs
      iapply wp_wand $$ Hwp
      iintro %v Hf
      iexfalso
      iexact Hf
    have hEM := server.EtcdMain.wp_linked (hG := hG) Qd cv (d.members.map peerOf) hMR
    iapply (hEM hcorr hretn (by rw [show cv.Discovery' = core.Discovery' from rfl, hcv]; rfl)) $$ [Hb Hown Htok Hsp Hstart Hmet] HΦ
    iframe Hpk Hcl
    rw [hQd]
    iframe Hb Hown Htok Hstart Hmet Haddr Hmain Hcfg Hdf Hhigh Hcap Hpk
    cases hlm : decide (lm = .revocable)
    · rw [if_neg (of_decide_eq_false hlm)]; itrivial
    · rw [if_pos (of_decide_eq_true hlm)]; iexact Hsp

end member


/-- **`distMainArm.law`**: `Stage1.etcdMainArm_of` at each member of a deployment without Maintenance clients, at no KV floor and the table of
`memberAddrD` (`Stage1.servedAs_plain`, `Stage1.addr_plain`). -/
theorem Stage1.distMainArm_law_holds : distMainArm.law := by
  intro _ _ _ _ G π input d bl c i lm Hd hcret hb Henv hlx hprefix hs Hfips Hmux
  exact ⟨Stage1.etcdMainArm_of c d bl i (d.withClientPlan input) (memberAddrD c d i) ⟨Hd, hcret, hb, Henv, hlx, hprefix, hs, Hfips, Hmux⟩
    none false (Stage1.memberSvc c d i)
    (fun L ht => Stage1.servedAs_plain c d i Henv L ht (by unfold etcdSteps at hb; omega) none false)
    (Stage1.addr_plain c d i)⟩

end etcd_dist.Skel
end Perennial.EtcdGrove

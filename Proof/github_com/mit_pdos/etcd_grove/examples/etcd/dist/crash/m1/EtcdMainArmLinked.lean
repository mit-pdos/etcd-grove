/-
**etcd's own main as the second arm of the crash theorems' member** (mainarm, 2026-12-28; plan piece J, `notes/real-startup-plan.md` section 5;
Lean-first, no Rocq counterpart).

`server.MainDeploymentLogger` runs each member either by `MainLogger` or by `EtcdMain` (`examples/etcd/dist/server/server.go`, the random choice of
`p2-realmain` `3ea5e612447`). Theorem A (`crash/robust/ThmA.lean`) takes the second arm as `Robust.EtcdMainArm`; here it is built at the crash theorems'
member `Stage1.memberI` (`Stage1.etcdMainArm_of`):

* `start` and `crash` are `Robust.memberGenL_startE` and `Robust.memberGenL_crash` (`DirLend.lean`), as in `Stage1.etcdMain_linked`;
* `call` is `server.EtcdMain`'s proof (the wrapper's checks, `Args`, then etcd's `main`) over `Stage1.etcdMain_started`, the call part of
  `Stage1.etcdMain_linked` (the same proof, from the started generation instead of `memberGenR`).

What it takes, besides the premises `Stage1.etcdMain_linked` has (`Stage1.EtcdMainOpen`):
* `laws`: `etcdmain.MainLaws` at the member's rows, and the right to listen on its two addresses from its start facts
  (`Stage1.mainLaws.law`): the Go laws other agents prove. They may assume (B5) that no SIGINT/SIGTERM is sent (`os.signal.NotifyQuiet.spec
  quietSigs`, given here from the trust-boundary axiom `os.signal.Notify.implOkQuietSigs`) and (B6) that `NOTIFY_SOCKET` is unset (given here
  from the wrapper's check `notifySocketSet`);
* `lvl`: the default log level's points-to from `logutil`'s package fact (on `p2-su-wrapper` `d87b1d5f220`, approved, not on this base).

`server.Args.spec` is proved (`Args.wp_linked`, with the quota since 2026-12-28).

`EtcdMainOpen` is needed only of a member with no health address: `MainDeploymentLogger` runs `MainLogger` at a member with one (zeldovich, 2026-12-28:
etcd's `main` would serve `/health` only beside `/metrics`, whose handler is not specified), so the arm's call is at a configuration with none
(`EtcdMainArm.call.law`), and `etcdMain_linked` runs `main` without `--listen-metrics-urls`.

Linking tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.EtcdMainLinked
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

/-- **The Go laws of etcd's `main` at member `i`** (the hypothesis `Stage1.etcdMain_linked` takes, `hlaws`, for every generation, configuration, log level
and floor), with the right to listen on the member's two addresses (`etcdMain_linked`'s rows `Ap [httpURL cv.Peer'] ∗ lisAddrProto cv.Client' P Q`) from its
start facts. `Ap`, `P`, `Q`, `Lp`, `V`, `W0` are the provers' choice. The laws may assume two facts of the environment, which `etcdMainArm_of` gives:
nobody sends SIGINT or SIGTERM (B5, `NotifyQuiet.spec quietSigs`: an assumption for now, `os.signal.Notify.implOkQuietSigs`), and `NOTIFY_SOCKET` is
unset (B6: `EtcdMain` checked it). After the rebase onto `p2-serveclients`, they are `etcdmain.MainLaws`' fields `notifyQuiet` and `notifySocketUnset`
(whose definition is this second premise). -/
abbrev Stage1.mainLaws.law (Addr : IProp etcdDistGF) (lm : lease.Mode) (pub : Bool) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (cv : server.Config) (lvl : GoString) (high : List EntryModel),
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∃ (Ap : List _root_.Perennial.net.url.URL → IProp etcdDistGF) (P Q : GoString → Proto etcdDistGF)
      (Lp : GoInterface → IProp etcdDistGF) (V W0 : Loc → IProp etcdDistGF),
      (os.signal.NotifyQuiet.spec (GF := etcdDistGF) (hG := hG) os.signal.quietSigs →
       Fs.fsEnv (L := hG.goose_localGS) go!"NOTIFY_SOCKET" = [] →
      etcdmain.MainLaws (GF := etcdDistGF) (hG := hG) Ap cv.Client' P Q Lp
        (Robust.memberStartedRow c d i lm d.cfg.auth true (some (etcd_dist.server.liveDfAt L)) pub false L high) V (etcdmain.serving W0)
        (Stage1.memberRet d L cv lvl W0)) ∧
      (configRepr cv d i ∗ memberDistFacts c d bl i Addr ⊢ |={⊤}=> Ap [httpURL cv.Peer'] ∗ lisAddrProto cv.Client' P Q)

/-- **What the second arm takes that no proof gives yet** (see the file header). -/
structure Stage1.EtcdMainOpen (Addr : IProp etcdDistGF) (lm : lease.Mode) (pub : Bool) : Prop where
  laws : Stage1.mainLaws.law c d bl i Addr lm pub
  lvl : ∀ L : GooseLocalGS etcdDistGF, letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain -∗
      ∃ lvl : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogLevel ↦□ lvl

/-- **`etcdmain.Main(args)` from a started generation**: `Stage1.etcdMain_linked`'s call, from what `Robust.memberGenL_startE` leaves of the member's
crash invariant (the cluster's facts, the machine's directories and the member's data directory lent, the run of the generation slot) instead of the
invariant itself. The same proof; `etcdMain_linked` could be restated over it. -/
theorem Stage1.etcdMain_started (Addr : IProp etcdDistGF) [Persistent Addr]
    (Hd : d.WellFormed) (hcret : c.γk.cret = cretOf d)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d)
    {lm : lease.Mode} (hlx : leaseModeOk d lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hs : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm) (Hfips : crypto.fips140.GodebugFips140Off) (pub : Bool)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (cv : server.Config) (lvl prog : GoString) (argsSl : GoSlice) (g : GoString → IProp etcdDistGF) (σ0 : GMap GoString Bool)
    (high : List EntryModel)
    (Ap : List _root_.Perennial.net.url.URL → IProp etcdDistGF) (P Q : GoString → Proto etcdDistGF)
    (Lp : GoInterface → IProp etcdDistGF) (V W0 : Loc → IProp etcdDistGF)
    (hlaws : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      etcdmain.MainLaws (GF := etcdDistGF) (hG := hG) Ap cv.Client' P Q Lp
        (Robust.memberStartedRow c d i lm d.cfg.auth true (some (etcd_dist.server.liveDfAt L)) pub false L high) V (etcdmain.serving W0)
        (Stage1.memberRet d L cv lvl W0))
    (γb γm : GName) (ds : MemberDur) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir) (hD : D.hasProxy = false) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    (-- the generation started (`Robust.memberGenL_startE`), and what the wrapper gives
     etcdstart.clusterFacts (memberClD c d bl).γ (memberClD c d bl).γk (memberClD c d bl).issued (memberClD c d bl).cnt (memberClD c d bl).wn
       (memberClD c d bl).fs (memberClD c d bl).gen ∗
     Fs.osInv ∗ Fs.osSharedInv R ∗ D.own R (memberDataDir (memberNameD d i)) qc ∗
     Robust.memberLentRun (Stage1.dirLend c d bl i (Stage1.memberSpecs c d bl i Hd hcret hb Henv hlx hprefix hs Hfips) Hd) L qc D γb γm ds ∗
     Stage1.wrapperGives L ∗
     -- the program's start: `etcdmain` initialized (`etcdmain.wp_initialize'`), its package state, its thread, and a package variable
     isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ∗ ownInitLb g σ0 ∗ threadTok ∗
     globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogLevel ↦□ lvl ∗
     -- the arguments
     argsSl ↦*□ (prog :: (Stage1.memberFlags d cv).map fun a => flag.argText a.name a.text) ∗
     -- the member's place in the deployment, and what the clients have seen (as in the crash theorems)
     configRepr cv d i ∗ memberDistFacts c d bl i Addr ∗ monoListLbOwn (c.view d.cfg.auth).kv.rlog high ∗ authExpiryCap d.cfg.auth c.γk ∗
     (if lm = .revocable then spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)) else iprop(True)) ∗
     -- the right to listen on its two addresses
     Ap [httpURL cv.Peer'] ∗ lisAddrProto cv.Client' P Q
     ⊢ WP (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Main)) (Val #argsSl)) {{ _v, False }}) := by
  have hStart := fun γm ds => Stage1.serverStart_linked c d bl i Addr Hd hcret hb Henv hlx hprefix hs Hfips pub L hL γm ds high
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 30 - 1) := ⟨by rw [show threadBound etcdDistGF = _ from ht]; unfold etcdThreads; omega⟩
  iintro ⟨#Hcf, #Hos, #Hsi, HD, Hrun, Hwrap, #Hmain, Hown, Htok, #Hlvl, #Hargs, #Hcfg, #Hdf, #Hhigh, #Hcap, Hsp, Hap, #Hac⟩
  iunfold Stage1.wrapperGives at Hwrap
  icases Hwrap with ⟨#Hpk, #Hpx, %henv⟩
  ihave %hcv : ⌜∃ m : Member, d.members[i]? = some m ∧ cv = configOf d m cv.Cluster'⌝ $$ []
  · iunfold configRepr at Hcfg
    icases Hcfg with ⟨%m, %h, -⟩
    ipureintro; exact ⟨m, h⟩
  obtain ⟨m, hm, hcv⟩ := hcv
  have hmem : m ∈ d.members := List.mem_of_getElem? hm
  -- the call
  have hok : cfgArgsOk (memberArgCfg cv) := by rw [hcv]; exact (configOf_argsOk Hd hmem cv.Cluster').1
  obtain ⟨hargs, hst, hP⟩ := mainArgs_startPremises (GF := etcdDistGF) (hG := hG) (d.members.map peerOf) hok lvl
  have hdir : go!"/tmp/etcd-grove-data/" ++ cv.Name' ++ go!".etcd" = memberDataDir (memberNameD d i) := by
    have hn : cv.Name' = memberNameD d i := by
      rw [hcv]; unfold memberNameD; rw [List.getD_eq_getElem?_getD, hm]; rfl
    rw [hn]; rfl
  have hverify : EtcdVerifyOff (GF := etcdDistGF) := etcdVerifyOff_of_env (henv _ ⟨go!"VERIFY", rfl⟩)
  have hmore : ∀ r0 : embed.CfgRefs,
      etcdmain.startMore (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) (Stage1.memberFlags d cv)) (memberPick d) ∧
      (etcdmain.startURLs (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) (Stage1.memberFlags d cv))).listenPeer = [httpURL cv.Peer'] ∧
      netutil.peerURLOf (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) (Stage1.memberFlags d cv)).vals.listenClient = httpURL cv.Client' := by
    intro r0
    have h1 := memberArgs_startMore Hd hmem cv.Cluster' r0 lvl
    rw [← hcv] at h1
    obtain ⟨hv, -, -⟩ := applyArgs_mainArgs (memberArgCfg cv) (d.members.map peerOf) r0 lvl
    refine ⟨h1, ?_, ?_⟩
    · unfold etcdmain.startURLs
      rw [hv]
      exact urlsSt_http cv.Peer'
    · rw [hv]
      exact peerURLOf_http cv.Client'
  have hret : (memberPick d).ret = cv.Retention' := by rw [hcv]; rfl
  have hmemS := fun r0 : embed.CfgRefs => Stage1.memberStart_linked c d bl i Addr Hd hcret hb Henv hlx hprefix hs Hfips L hlaws.timeoutTransport
    hL ht cv m hm hcv go!"" r0 lvl (memberPick d) rfl hret R qc D γb γm ds high hverify
  have hStartEtcd := embed.StartEtcd.wp_linked (GF := etcdDistGF) (hG := hG) Ap cv.Client' P Q Lp (errReadable (hG := hG))
    (Robust.memberBuiltRow (Stage1.memberI c d bl i) c d i lm d.cfg.auth true L γm ds high)
    (Robust.memberStartedRow c d i lm d.cfg.auth true (some (etcd_dist.server.liveDfAt L)) pub false L high) V (etcdmain.serving W0)
    errReadable_ne_nil (etcdmain.serving_memberID W0) (hStart γm ds) hlaws.peerListeners
    hlaws.servePeers hlaws.serveClients hlaws.gomaxprocs hlaws.numCPU hlaws.parseDuration
  have hstart := etcdmain.startEtcd.wp_atArgs (GF := etcdDistGF) (hG := hG) Ap _ _ _ _
    (etcdmain.startEtcd.wp_linked Ap _ _ _ _ (etcdmain.serving_runs W0) hStartEtcd hlaws.compact)
    _ lvl (Stage1.memberFlags d cv) (memberPick d) R qc D [httpURL cv.Peer'] (httpURL cv.Client') hmore
    (etcdVerifyUnset_of_env (henv _ ⟨go!"VERIFY", rfl⟩)) hmemS
  have hMain := etcdmain.Main.wp_linked (GF := etcdDistGF) (hG := hG) _ _ lvl (Stage1.memberFlags d cv) R qc D
    (etcdmain.startEtcdOrProxyV2.wp_linked _ _ lvl (Stage1.memberFlags d cv) R qc D hlaws.storeTracing hstart hlaws.afterStart
      hlaws.multiWriter hlaws.lastIndexByte hlaws.toUpper hlaws.replaceAll hlaws.parseDuration hlaws.compact)
  iapply hMain argsSl prog _ g σ0 hargs hst (henv _ ⟨go!"VERSION", rfl⟩) (fun n _ _ => henv _ ⟨n.map flags.envByte, rfl⟩) hP hD
    $$ [HD Hown Hap Hrun Htok Hsp]
  · rw [hdir]
    iframe Hmain Hlvl
    isplitr
    · iExactEq Hos; rfl
    isplitr
    · iExactEq Hsi; rfl
    iframe HD Hown Hargs
    iunfold etcdmain.startNeeds
    isplitr
    · iPkgInit
    isplitr
    · iPkgInit
    iframe Hap
    isplitr
    · isplitr
      · ipureintro; rfl
      iexact Hac
    iunfold Robust.memberFm
    iframe Hpk Hcfg Hdf Hcf Hhigh Hcap Hpx
    isplitr
    · iExactEq Hsi; rfl
    iframe Hrun Htok Hsp
  inext
  iintro %v Hf
  iexact Hf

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

/-- **The second arm at the crash theorems' member** (see the file header), over `Stage1.EtcdMainOpen`. `actual` is the deployment that runs (the
members of `d`, the client plan of the input). -/
noncomputable def Stage1.etcdMainArm_of (actual : Deployment) (Addr : IProp etcdDistGF) [Persistent Addr]
    (Hd : d.WellFormed) (hcret : c.γk.cret = cretOf d)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d)
    {lm : lease.Mode} (hlx : leaseModeOk d lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hs : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm) (Hfips : crypto.fips140.GodebugFips140Off) (pub : Bool)
    (hO : (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).health = go!"" → Stage1.EtcdMainOpen c d bl i Addr lm pub) :
    Robust.EtcdMainArm (Stage1.memberI c d bl i) c d actual bl i Addr := by
  have hcrash := (Stage1.liveLaws c d bl i Addr Hd hcret hb Henv hlx hprefix hs Hfips
    (fun L => CorruptionCheck.corruptLinks_law_holds (hG := ⟨G, atCtx L⟩)) pub).crash
  have hS := Stage1.memberSpecs c d bl i Hd hcret hb Henv hlx hprefix hs Hfips
  refine
    { W := GName × GName × GName × MemberDur × (Stage1.dirLend c d bl i hS Hd).Win
      keep := Stage1.armKeep c d bl i Hd hS
      run := Stage1.armRun c d bl i Hd hS
      start := ?_
      crash := ?_
      call := ?_ }
  · intro L E
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    iintro H
    imod Robust.memberGenL_startE (Stage1.dirLend c d bl i hS Hd) L E $$ H with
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
    iapply (Robust.memberGenL_crash (Stage1.dirLend c d bl i hS Hd) hcrash L L' V' hL hL' w.1 w.2.1 w.2.2.1 w.2.2.2.2 w.2.2.2.1) $$
      Hcf Hslot Htkh Hlc Hcr Hrest Hic Hosi
  · intro L w cv high tbl σ0 Hwf hHealth hL ht
    obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
    simp only at hL
    subst lc
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩
    let core := { cv with Auth' := d.cfg.auth }
    iintro %Φ ⟨#Hpk, Htok, #Hcfga, #Hcfg, Hown, #Hdf, #Hhigh, #Hcap, Hsp, Hrun⟩ HΦ
    ihave %hcv : ⌜∃ m : Member, d.members[i]? = some m ∧ core = configOf d m core.Cluster'⌝ $$ []
    · iunfold configRepr at Hcfg
      icases Hcfg with ⟨%m, %h, -⟩
      ipureintro; exact ⟨m, h⟩
    obtain ⟨m, hm, hcv⟩ := hcv
    have hmem : m ∈ d.members := List.mem_of_getElem? hm
    have hnh : (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).health = go!"" := by
      have h1 : core.Health' = m.health := by rw [hcv]; rfl
      rw [List.getD_eq_getElem?_getD, hm]
      exact h1.symm.trans hHealth
    have hO := hO hnh
    have hok := (configOf_argsOk Hd hmem cv.Cluster').1
    have hcorr : 0 ≤ sint.Z cv.CorruptCheckTime' := by
      have := hok.corrupt; rw [show cv.CorruptCheckTime' = core.CorruptCheckTime' from rfl, hcv]; exact this
    have hretn : cv.CompactorMode' = go!"periodic" → 0 ≤ sint.Z cv.Retention' := by
      intro _
      have := (configOf_argsOk Hd hmem cv.Cluster').2
      rw [show cv.Retention' = core.Retention' from rfl, hcv]; exact this
    -- the default log level, and etcd's main laws at it
    ihave #Hmain : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain $$ []
    · iPkgInit
    icases (hO.lvl (⟨fl, lctx, nh, gs, th, cr⟩ : GooseLocalGS etcdDistGF)) $$ Hmain with ⟨%lvl, #Hlvl⟩
    obtain ⟨Ap, P, Q, Lp, V, W0, hlaws, hAp⟩ := hO.laws (⟨fl, lctx, nh, gs, th, cr⟩ : GooseLocalGS etcdDistGF) core lvl high
    have hAp' : configRepr core d i ∗ memberDistFacts c d bl i Addr ⊢
        |={⊤}=> Ap [httpURL core.Peer'] ∗ lisAddrProto core.Client' P Q := hAp
    ihave Hapf := hAp' $$ [Hcfg Hdf]
    · iframe Hcfg Hdf
    iapply fupd_wp
    imod Hapf with ⟨Hap, #Hac⟩
    imodintro
    iunfold Stage1.armRun at Hrun
    icases Hrun with ⟨#Hcf, %R, %qc, %D, %hD, #Hos, #Hsi, HD, Hrun⟩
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
      etcdstart.clusterFacts (memberClD c d bl).γ (memberClD c d bl).γk (memberClD c d bl).issued (memberClD c d bl).cnt (memberClD c d bl).wn
        (memberClD c d bl).fs (memberClD c d bl).gen ∗
      Fs.osInv ∗ Fs.osSharedInv R ∗ D.own R (memberDataDir (memberNameD d i)) qc ∗
      Robust.memberLentRun (Stage1.dirLend c d bl i hS Hd) (⟨fl, lctx, nh, gs, th, cr⟩ : GooseLocalGS etcdDistGF) qc D w.2.1 w.2.2.1 w.2.2.2.1 ∗
      ownInitLb tbl σ0 ∗ threadTok ∗
      (if lm = .revocable then spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)) else iprop(True)) ∗
      Ap [httpURL core.Peer'] ∗ lisAddrProto core.Client' P Q ∗
      isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
      isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ∗
      globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogLevel ↦□ lvl ∗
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
      have hlaws := hlaws os.signal.Notify.wp_proofQuietSigs hns'
      have henv : ∀ n : GoString, go!"ETCD_" <+: n → Fs.fsEnv (L := (⟨fl, lctx, nh, gs, th, cr⟩ : GooseLocalGS etcdDistGF)) n = [] := hclean.get
      icases HQ with ⟨#Hcf', #Hos', #Hsi', HD, Hrun, Hown, Htok, Hsp, Hap, #Hac', #Hpk', #Hmain', #Hlvl', #Hcfg', #Hdf', #Hhigh', #Hcap'⟩
      ihave Hwp := Stage1.etcdMain_started c d bl i Addr Hd hcret hb Henv hlx hprefix hs Hfips pub (⟨fl, lctx, nh, gs, th, cr⟩ : GooseLocalGS etcdDistGF) rfl ht core lvl go!"etcd" argsSl tbl σ0 high
        Ap P Q Lp V W0 hlaws w.2.1 w.2.2.1 w.2.2.2.1 R qc D hD $$ [Hcf' Hos' Hsi' HD Hrun Hown Htok Hsp Hap]
      · iframe Hcf' Hos' Hsi' HD Hrun Hown Htok Hsp Hap Hmain' Hlvl' Hcfg' Hdf' Hhigh' Hcap' Hac'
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
    iapply (hEM hcorr hretn) $$ [HD Hrun Hown Htok Hsp Hap] HΦ
    iframe Hpk Hcl
    rw [hQd]
    iframe Hcf Hos Hsi HD Hrun Hown Htok Hap Hac Hmain Hlvl Hcfg Hdf Hhigh Hcap Hpk
    cases hlm : decide (lm = .revocable)
    · rw [if_neg (of_decide_eq_false hlm)]; itrivial
    · rw [if_pos (of_decide_eq_true hlm)]; iexact Hsp

end member


/-- **The second arm's open inputs, at every member** (mainarm, 2026-12-28; see the file header): a member with no health address
gets `Stage1.EtcdMainOpen` (etcd's `main` laws at its rows, the log level's points-to) at some `pub`; a member with one never runs etcd's
`main`. The hypothesis `etcd_safe_of_mainLaws` takes for the members of a deployment without Maintenance clients. -/
abbrev Stage1.distMainOpen.law : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions],
      letI := etcdNetExtsCrashInterpD4b
      ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (input d : Deployment) (bl : List LogEntry) (c : ClusterNames) (i : Nat)
        (lm : lease.Mode), d.WellFormed → leaseModeOk d lm → Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm →
        (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).health = go!"" →
          ∃ pub, Stage1.EtcdMainOpen c d bl i (memberAddrD c d i) lm pub

/-- **`distMainArm.law` from the open inputs**: `Stage1.etcdMainArm_of` at each member (with a health address, at no open input: its arm's call
never happens). -/
theorem Stage1.distMainArm_law_of_open (hO : Stage1.distMainOpen.law) : distMainArm.law := by
  intro _ _ _ _ G π input d bl c i lm Hd hcret hb Henv hlx hprefix hs Hfips
  by_cases hh : (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).health = go!""
  · obtain ⟨pub, hOp⟩ := hO input d bl c i lm Hd hlx hs hh
    exact ⟨Stage1.etcdMainArm_of c d bl i (d.withClientPlan input) (memberAddrD c d i) Hd hcret hb Henv hlx hprefix hs Hfips pub (fun _ => hOp)⟩
  · exact ⟨Stage1.etcdMainArm_of c d bl i (d.withClientPlan input) (memberAddrD c d i) Hd hcret hb Henv hlx hprefix hs Hfips false
      (fun h => absurd h hh)⟩

end etcd_dist.Skel
end Perennial.EtcdGrove

/-
**etcd's real `main`, at a deployment's member, crash included** (p2-su-start, 2026-12-25; Lean-first, no Rocq counterpart).

`Stage1.etcdMain_linked`: from the member's crash invariant (`Robust.memberGenR`, what every generation of the crash theorems starts from), the call
`etcdmain.Main(args)` is safe and never returns, and a crash at any time leaves the crash invariant of the next generation. `args` is the program's name
and the member's flags (`mainArgs`, the text of `server.Args`) without a metrics address.

**What it says today: nothing.** One of its Go hypotheses, `etcdmain.MainLaws.storeTracing`, is false: `startEtcdOrProxyV2` stores to `grpc.EnableTracing`,
which grpc's package fact keeps read-only for good, and with that fact the law gives the store any postcondition. Every program is then safe after the store, so the theorems
here, which take `MainLaws`, say nothing until the change of that variable to a start cell replaces the law (`notes/real-startup-plan.md`, section 9).
What the proof shows is that the pieces proved so far fit together, and the statement lists what is left:

* `etcdmain.MainLaws`: the Go functions with no proof, or with a trust-boundary spec that is not proved, or not linked yet;
* `Stage1.wrapperGives`: what the Go wrapper around `etcdmain.Main` checks or initializes, and nothing in etcd does;
* the premises that `Stage1.liveLaws` and the crash theorems have already (`WellFormed`, `EtcdEnv`, the names of the start, the bounds of adequacy);
* the rows of the precondition, each with a comment that says who gives it.

`Stage1.etcdMain_linked` is for any KV floor `g` of the member and any service table `Svc` that the member serves (`Stage1.ServedAs`). Its instances
are the three classes of deployment of the crash theorems (`robust/ThmA.lean`): `Stage1.etcdMain_plain` (no maintenance client, auth on or off, no floor:
`memberAddrD`), `Stage1.etcdMain_maint` (`clusterStartDCC_maint`) and `Stage1.etcdMain_snapshot` (`clusterStartDCC_maint_snapshot`).

It is the composition of two parts, which the crash theorems' boot needs apart: `Stage1.etcdMain_boot`, before the program's first step, takes the crash
invariant alone and gives the crash part; `Stage1.etcdMain_run` takes what it leaves (`Stage1.mainBooted`) and the rows that exist only later.

**Not covered: a member started with `--listen-metrics-urls`** (its `Member.health`), which `memberFlags` leaves out.

Linking tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberStartLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberPeersLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberClientsKeepaliveLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.StartMore
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.StartEtcdLinked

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

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The Go laws that `etcdmain.Main` still rests on**, for a member whose clients call `Svc`. -/
structure etcdmain.MainLaws (Svc : GrpcSvc GF) : Prop where
  /-- What serving the clients needs: grpc's `Stop`, the preface, `http.Server.Serve` with no connection, and three handlers. -/
  serveClients : embed.ServeClientsLaws (GF := GF) (hG := hG) Svc
  /-- `signal.Notify` and what a signal may do: not decided. -/
  handleInterrupts : osutil.HandleInterrupts.law (GF := GF) (hG := hG)
  /-- `daemon.SdNotify`, by `NOTIFY_SOCKET`: not decided. -/
  notifySystemd : etcdmain.notifySystemd.law (GF := GF) (hG := hG)
  /-- **False**: it stores to a variable that grpc's package fact keeps read-only, so whatever takes this structure says nothing yet (see the file header). -/
  storeTracing : etcdmain.storeTracing.law (GF := GF) (hG := hG)
  /- functions translated by name only, or facts that a package's initialization does not give -/
  gomaxprocs : runtime.GOMAXPROCS.law (GF := GF) (hG := hG)
  numCPU : runtime.NumCPU.law (GF := GF) (hG := hG)
  urlsString : types.URLs.String.law (GF := GF) (hG := hG)
  timeoutTransport : transport.NewTimeoutTransport.specReadable (GF := GF) (hG := hG)
  compact : slices.Compact.spec (GF := GF) (hG := hG)
  sprintfEnabled : featuregate.sprintfEnabled.law (GF := GF) (hG := hG)

end laws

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

/-- **What only the Go wrapper gives.** The deployment's program calls `etcdmain.Main` from `server.EtcdMain` (`examples/etcd/dist/server/etcdmain.go`, branch `p2-realmain`; not on this
branch), which returns first if a proxy variable is set (`proxyEnvSet`) or any variable that starts with `ETCD_` is (`etcdEnvSet`), and whose package is
initialized. A program that calls `etcdmain.Main` with no such check does not have this. -/
def Stage1.wrapperGives (L : GooseLocalGS etcdDistGF) : IProp etcdDistGF :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
    http.noProxyEnv (hG := hG) ∗
    ⌜∀ n : GoString, go!"ETCD_" <+: n → Fs.fsEnv (L := atCtx L) n = []⌝)

/-- The flags of the member with configuration `cv`, without a metrics address. -/
abbrev Stage1.memberFlags (cv : server.Config) : List etcdmain.MainArg := mainArgs (memberArgCfg cv) (d.members.map peerOf)

/-- **What the crash theorems know of member `i`'s cluster and environment** before it starts, at the lease mode `lm` (`Stage1.liveLaws`' hypotheses, and the
run's `GODEBUG`). -/
structure Stage1.MainPremises (lm : lease.Mode) : Prop where
  wf : d.WellFormed
  cret : c.γk.cret = cretOf d
  steps : receiptBound etcdDistGF ≤ etcdSteps
  env : EtcdEnv d
  mode : leaseModeOk d lm
  leasePrefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps
  start : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm
  fips : crypto.fips140.GodebugFips140Off
  mux : net.http.godebugHttpmuxgo121 ≠ go!"1"

/-- **`etcdmain.Main(args)` at member `i` of a well-formed deployment, in one generation `L` of its machine**, with the KV floor `g` and the service table
`Svc` (see the file header; **the theorem that proves it says nothing today**, because `etcdmain.MainLaws.storeTracing` is false). After an update, two parts: the call is safe and never
returns; and, whenever the machine crashes, the next generation `L'` has the member's crash invariant again. -/
abbrev Stage1.etcdMain.law (Addr : IProp etcdDistGF) (lm : lease.Mode) (g : Option GName) (Svc : GrpcSvc etcdDistGF)
    (L : GooseLocalGS etcdDistGF) (cv : server.Config) (lvl prog : GoString) (argsSl : GoSlice) (ig : GoString → IProp etcdDistGF)
    (σ0 : GMap GoString Bool) (high : List EntryModel) : Prop :=
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    (-- the member's crash invariant, and what the wrapper gives
     Robust.memberGenR (Stage1.memberI c d bl i) (memberClD c d bl) L ∗ Stage1.wrapperGives L ∗
     -- the program's start: `etcdmain` initialized (`etcdmain.wp_initialize'`), its package state, its thread, and a package variable
     isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ∗ ownInitLb ig σ0 ∗ threadTok ∗
     globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogLevel ↦□ lvl ∗
     -- the arguments
     argsSl ↦*□ (prog :: (Stage1.memberFlags d cv).map fun a => flag.argText a.name a.text) ∗
     -- the member's place in the deployment, and what the clients have seen (as in the crash theorems)
     configRepr cv d i ∗ memberDistFacts c d bl i Addr ∗ monoListLbOwn (c.view d.cfg.auth).kv.rlog high ∗ authExpiryCap d.cfg.auth c.γk ∗
     (if lm = .revocable then spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)) else iprop(True)) ∗
     -- the right to listen on its client address (`memberDistFacts` has the peer address's protocol). The next row implies it, but only grpc's own
     -- modules can prove that: `grpcAddrAt` is sealed, and its law `grpcAddrAt_proto` does not name the protocols
     lisAddrProto cv.Client' (fun _ => grpcCliPI Svc) (fun _ => grpcSrvPI Svc) ∗
     -- its client address is the one its clients call
     (∃ σ : NetSlotGS, grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) cv.Client' Svc) ∗
     -- its generation's start of what the clients have seen (`memberBoth_alloc`, from the invariant of `etcd_dist`'s boot)
     startBoth d.cfg.auth g (c.view d.cfg.auth) (memberIdD d i) high ∗
     -- the program's rights to register promhttp's two metrics (`Stage1.wrapperInit_metricsRights`)
     embed.metricsRights (hG := hG)
     ⊢ |={⊤}=>
      WP (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Main)) (Val #argsSl)) {{ _v, False }} ∗
      (∀ (L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist), ⌜L'.goose_go_local_context = lctx⌝ -∗ £ 1 -∗ crashed (hC := L.goose_crashGS) -∗
        Fs.crashRest etcdCQ (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
        idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗ Fs.osInv (L := L') ={⊤}=∗
        Robust.memberGenR (Stage1.memberI c d bl i) (memberClD c d bl) L'))

variable {c d bl i} in
/-- The member's data directory as the boot part lends it (`Stage1.dirLend`), from the premises. -/
abbrev Stage1.mainLend {lm : lease.Mode} (hp : Stage1.MainPremises c d bl i lm) :=
  Stage1.dirLend c d bl i (Stage1.memberSpecs c d bl i hp.wf hp.cret hp.steps hp.env hp.mode hp.leasePrefix hp.start hp.fips) hp.wf

variable {c d bl i} in
/-- **What the boot part leaves for the run** (exclusive), in the generation `L`: the cluster's facts, the file system's invariant, the member's data directory
with what goes back with it when `NewServer` starts (`Robust.memberLentRun`: the generation's slot and the run's token). It names no package state, so it can be
had before the program's first step and kept while the packages are initialized. -/
def Stage1.mainBooted {lm : lease.Mode} (hp : Stage1.MainPremises c d bl i lm) (L : GooseLocalGS etcdDistGF) : IProp etcdDistGF :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(etcdstart.clusterFacts (memberClD c d bl).γ (memberClD c d bl).γk (memberClD c d bl).issued (memberClD c d bl).cnt (memberClD c d bl).wn
      (memberClD c d bl).fs (memberClD c d bl).gen ∗
    ∃ (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir) (γb γm : GName) (ds : Robust.MemberDur),
      ⌜D.hasProxy = false⌝ ∗ Fs.osInv ∗ Fs.osSharedInv R ∗ D.own R (memberDataDir (memberNameD d i)) qc ∗
      Robust.memberLentRun (Stage1.mainLend hp) L qc D γb γm ds)

/-- **What the boot part leaves for a crash**: whenever the generation `L` crashes, the next generation `L'` has the member's crash invariant again. Its
premises are what the crash handler of the crash theorems has (`robust/ThmA.lean`). -/
abbrev Stage1.mainCrash (L : GooseLocalGS etcdDistGF) : IProp etcdDistGF :=
  iprop(∀ (L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist), ⌜L'.goose_go_local_context = lctx⌝ -∗ £ 1 -∗ crashed (hC := L.goose_crashGS) -∗
    Fs.crashRest etcdCQ (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
    idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗ Fs.osInv (L := L') ={⊤}=∗
    Robust.memberGenR (Stage1.memberI c d bl i) (memberClD c d bl) L')

/-- **The boot part of `Stage1.etcdMain_linked`**: from the member's crash invariant alone, before the program's first step, what the run needs of it and the
crash part. It is where the crash theorems put the invariant in the generation's slot. -/
theorem Stage1.etcdMain_boot {lm : lease.Mode} (hp : Stage1.MainPremises c d bl i lm)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx) :
    Robust.memberGenR (Stage1.memberI c d bl i) (memberClD c d bl) L ⊢ |={⊤}=> Stage1.mainBooted hp L ∗ Stage1.mainCrash c d bl i L := by
  have hcrash := (Stage1.liveLaws c d bl i iprop(True) hp.wf hp.cret hp.steps hp.env hp.mode hp.leasePrefix hp.start hp.fips
    (fun L => CorruptionCheck.corruptLinks_law_holds (hG := ⟨G, atCtx L⟩)) (server.needPub lm none) false).crash
  obtain ⟨l, hl⟩ : ∃ l, l = Stage1.mainLend hp := ⟨_, rfl⟩
  iintro Hgen
  imod Robust.memberGenL_start l L $$ Hgen with
    ⟨#Hcf, %γh, %γb, %γm, %ds, %x, %R, %qc, %D, %hD, #Hos, #Hsi, HD, Hrun, #Hslot, Htkh⟩
  imodintro
  isplitr [Htkh]
  · iunfold Stage1.mainBooted
    rw [← hl]
    isplitr
    · iexact Hcf
    iexists R, qc, D, γb, γm, ds
    iframe HD Hrun
    isplitr
    · ipureintro; exact hD
    isplitr
    · iExactEq Hos; rfl
    iExactEq Hsi; rfl
  · iintro %L' %V' %hL' Hlc Hcr Hrest Hic Hosi
    obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
    simp only at hL
    subst hL
    iapply Robust.memberGenL_crash l hcrash ⟨fl, lc, nh, gs, th, cr⟩ L' V' rfl hL' γh γb γm x ds $$ Hcf Hslot Htkh Hlc Hcr Hrest Hic Hosi

omit [ExtSemantics clockExt] [ClockSemOk] in
/-- The flags do not have the deployment's auth mode: at the call of `MainLogger`, the crash theorems have the member's configuration with the client plan's
(`Deployment.withClientPlan`), and `configRepr` at `d` for the one with `d`'s. -/
theorem Stage1.memberFlags_auth (cv : server.Config) (b : Bool) : Stage1.memberFlags d { cv with Auth' := b } = Stage1.memberFlags d cv := rfl

/-- **The run part of `Stage1.etcdMain_linked`**: from what the boot part leaves (`Stage1.mainBooted`) and the other rows of `Stage1.etcdMain.law`, the call is
safe and never returns. It takes the package state (`ownInitLb`) and not `startOver`: `main` still writes at the program's start (`grpclog.SetLoggerV2`) and
borrows `rafthttp`'s two timeouts, both by the holder of the package state. It ends the start itself, before `StartEtcd`.

**Not yet meaningful**: `MainLaws` contains `storeTracing.law`, which is false (it stores to a variable whose package fact makes it read-only), so the
hypotheses cannot be met until the `EnableTracing` conversion. -/
theorem Stage1.etcdMain_run (Addr : IProp etcdDistGF) [Persistent Addr] {lm : lease.Mode} (hp : Stage1.MainPremises c d bl i lm)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (g : Option GName) (backup : Bool) (Svc : GrpcSvc etcdDistGF) (hS : Stage1.ServedAs c d i g backup Svc L)
    (cv : server.Config) (lvl prog : GoString) (argsSl : GoSlice) (ig : GoString → IProp etcdDistGF) (σ0 : GMap GoString Bool)
    (high : List EntryModel)
    (hlaws : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      etcdmain.MainLaws (GF := etcdDistGF) (hG := hG) Svc) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    -- the rows are those of `Stage1.etcdMain.law`, in its order, `Robust.memberGenR` replaced
    Stage1.mainBooted hp L ∗ Stage1.wrapperGives L ∗
     isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ∗ ownInitLb ig σ0 ∗ threadTok ∗
     globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogLevel ↦□ lvl ∗
     argsSl ↦*□ (prog :: (Stage1.memberFlags d cv).map fun a => flag.argText a.name a.text) ∗
     configRepr cv d i ∗ memberDistFacts c d bl i Addr ∗ monoListLbOwn (c.view d.cfg.auth).kv.rlog high ∗ authExpiryCap d.cfg.auth c.γk ∗
     (if lm = .revocable then spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)) else iprop(True)) ∗
     lisAddrProto cv.Client' (fun _ => grpcCliPI Svc) (fun _ => grpcSrvPI Svc) ∗
     (∃ σ : NetSlotGS, grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) cv.Client' Svc) ∗
     startBoth d.cfg.auth g (c.view d.cfg.auth) (memberIdD d i) high ∗
     embed.metricsRights (hG := hG)
     ⊢ WP (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Main)) (Val #argsSl)) {{ _v, False }} := by
  obtain ⟨l, hl⟩ : ∃ l, l = Stage1.mainLend hp := ⟨_, rfl⟩
  obtain ⟨Hd, hcret, hb, Henv, hlx, hprefix, hs, Hfips, Hmux⟩ := hp
  have hl' : l = Stage1.dirLend c d bl i (Stage1.memberSpecs c d bl i Hd hcret hb Henv hlx hprefix hs Hfips) Hd := hl
  have hStart := fun γm ds => Stage1.serverStart_linked c d bl i Addr Hd hcret hb Henv hlx hprefix hs Hfips (server.needPub lm g) backup L hL γm ds high
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 30 - 1) := ⟨by rw [show threadBound etcdDistGF = _ from ht]; unfold etcdThreads; omega⟩
  iintro ⟨Hgen, Hwrap, #Hmain, Hown, Htok, #Hlvl, #Hargs, #Hcfg, #Hdf, #Hhigh, #Hcap, Hsp, #Hlis, #Hac, Hstart, Hmet⟩
  iunfold Stage1.wrapperGives at Hwrap
  icases Hwrap with ⟨#Hpk, #Hpx, %henv⟩
  ihave %hcv : ⌜∃ m : Member, d.members[i]? = some m ∧ cv = configOf d m cv.Cluster'⌝ $$ []
  · iunfold configRepr at Hcfg
    icases Hcfg with ⟨%m, %h, -⟩
    ipureintro; exact ⟨m, h⟩
  obtain ⟨m, hm, hcv⟩ := hcv
  have hmem : m ∈ d.members := List.mem_of_getElem? hm
  haveI : ThreadBoundLe etcdDistGF (2 ^ 30) := ⟨by rw [show threadBound etcdDistGF = _ from ht]; unfold etcdThreads; omega⟩
  have hpeer : cv.Peer' = m.peer := by rw [hcv]; rfl
  have hdirm : go!"http://" ++ m.peer ∈ dirD d (memberIdD d i) := by
    rw [show memberIdD d i = memberId (go!"http://" ++ m.peer) d.token from ids_getD d i m hm, dirD_self d Hd.idsNodup.1 i m hm]; simp
  ihave #Hap : embed.peerAp (hG := hG) m.peer ((Stage1.peerHttp c d L).proto m.peer) [httpURL cv.Peer'] $$ []
  · iunfold memberDistFacts at Hdf
    icases Hdf with ⟨#Hpaf, -⟩
    unfold embed.peerAp
    isplitr
    · ipureintro; exact ⟨_, rfl, hpeer⟩
    ihave #Hp := peerFactAt c.net c.γ c.γk d (memberIdD d i) m.peer hdirm $$ Hpaf
    iExactEq Hp; rfl
  iunfold Stage1.mainBooted at Hgen
  rw [← hl]
  icases Hgen with ⟨#Hcf, %R, %qc, %D, %γb, %γm, %ds, %hD, #Hos, #Hsi, HD, Hrun⟩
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
  rw [← hl'] at hmemS
  have hStartEtcd := embed.StartEtcd.wp_linked (GF := etcdDistGF) (hG := hG) (Stage1.peerHttp c d L) m.peer cv.Client'
    (fun _ => grpcCliPI Svc) (fun _ => grpcSrvPI Svc) (Stage1.clientFrom c d i g Svc cv.Client' L high) (errReadable (hG := hG))
    (Robust.memberBuiltRow (Stage1.memberI c d bl i) c d i lm d.cfg.auth true L γm ds high)
    (Robust.memberStartedRow c d i lm d.cfg.auth true (some (Stage1.memberDf c backup L)) (server.needPub lm g) false L high)
    (Robust.memberServedRow c d i lm d.cfg.auth true (some (Stage1.memberDf c backup L)) (server.needPub lm g) false L high) (etcdmain.serving (fun _ => iprop(True)))
    errReadable_ne_nil (etcdmain.serving_memberID _) (hStart γm ds) (Robust.memberStartedRow_level1 c d i lm _ true _ (server.needPub lm g) false L high)
    (Robust.memberServedRow_level1 c d i lm _ true _ (server.needPub lm g) false L high)
    (Stage1.newPeerHandler_linked c d bl i Hd m hm d.cfg.auth hs Hmux true _ (server.needPub lm g) false L ht high)
    (Stage1.serveClients_linkedKeepalive c d bl i Henv hs g backup false Svc L ht (by unfold etcdSteps at hb; omega) cv.Client' high hS hlaws.serveClients)
    hlaws.gomaxprocs hlaws.numCPU
  have hstart := etcdmain.startEtcd.wp_atArgs (GF := etcdDistGF) (hG := hG) _ _ _ _ _
    (etcdmain.startEtcd.wp_linked _ _ _ _ _ (etcdmain.serving_runs _) hStartEtcd hlaws.compact)
    _ lvl (Stage1.memberFlags d cv) (memberPick d) R qc D [httpURL cv.Peer'] (httpURL cv.Client') hmore
    (etcdVerifyUnset_of_env (henv _ ⟨go!"VERIFY", rfl⟩)) hmemS
  have hMain := etcdmain.Main.wp_linked (GF := etcdDistGF) (hG := hG) _ _ lvl (Stage1.memberFlags d cv) R qc D
    (etcdmain.startEtcdOrProxyV2.wp_linked _ _ lvl (Stage1.memberFlags d cv) R qc D hlaws.storeTracing hstart
      (etcdmain.afterStart.wp_linked _ lvl _ (memberPick d) (fun r0 => (hst r0).2.1) hlaws.handleInterrupts hlaws.notifySystemd hlaws.urlsString)
      hlaws.sprintfEnabled hlaws.compact)
  iapply hMain argsSl prog _ ig σ0 hargs hst (henv _ ⟨go!"VERSION", rfl⟩) (fun n _ _ => henv _ ⟨n.map flags.envByte, rfl⟩) hP hD
    $$ [HD Hown Hrun Htok Hsp Hstart Hmet]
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
    isplitl [Hstart Hmet]
    · isplitr
      · isplitr
        · ipureintro; rfl
        iexact Hlis
      iunfold Stage1.clientFrom
      iframe Hac Hstart Hmet
      iapply kvWlIsM_none
      rw [show (c.view d.cfg.auth).kv = (memberClD c d bl).γk from rfl, ← kvWlIsM_false]
      iapply etcdstart.clusterFacts_pin
      iexact Hcf
    iunfold Robust.memberFm
    iframe Hpk Hcfg Hdf Hcf Hhigh Hcap Hpx
    isplitr
    · iExactEq Hsi; rfl
    iframe Hrun Htok Hsp
  inext
  iintro %v Hf
  iexact Hf

/-- `Stage1.etcdMain.law` at any table that the member serves: the boot part, then the run part.

**Not yet meaningful**: `MainLaws` contains `storeTracing.law`, which is false (it stores to a variable whose package fact makes it read-only), so the
hypotheses cannot be met until the `EnableTracing` conversion. -/
theorem Stage1.etcdMain_linked (Addr : IProp etcdDistGF) [Persistent Addr] {lm : lease.Mode} (hp : Stage1.MainPremises c d bl i lm)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (g : Option GName) (backup : Bool) (Svc : GrpcSvc etcdDistGF) (hS : Stage1.ServedAs c d i g backup Svc L)
    (cv : server.Config) (lvl prog : GoString) (argsSl : GoSlice) (ig : GoString → IProp etcdDistGF) (σ0 : GMap GoString Bool)
    (high : List EntryModel)
    (hlaws : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      etcdmain.MainLaws (GF := etcdDistGF) (hG := hG) Svc) :
    Stage1.etcdMain.law c d bl i Addr lm g Svc L cv lvl prog argsSl ig σ0 high := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨Hgen, Hrows⟩
  imod Stage1.etcdMain_boot c d bl i hp L hL $$ Hgen with ⟨Hb, Hcrash⟩
  imodintro
  isplitr [Hcrash]
  · iapply Stage1.etcdMain_run c d bl i Addr hp L hL ht g backup Svc hS cv lvl prog argsSl ig σ0 high hlaws $$ [$Hb $Hrows]
  iexact Hcrash

/-- **A deployment with no maintenance client**, auth on or off: no KV floor, and the table of `memberAddrD`.

**Not yet meaningful**: `MainLaws` contains `storeTracing.law`, which is false (it stores to a variable whose package fact makes it read-only), so the
hypotheses cannot be met until the `EnableTracing` conversion. -/
theorem Stage1.etcdMain_plain (Addr : IProp etcdDistGF) [Persistent Addr] {lm : lease.Mode} (hp : Stage1.MainPremises c d bl i lm)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (cv : server.Config) (lvl prog : GoString) (argsSl : GoSlice) (ig : GoString → IProp etcdDistGF) (σ0 : GMap GoString Bool)
    (high : List EntryModel)
    (hlaws : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      etcdmain.MainLaws (GF := etcdDistGF) (hG := hG) (Stage1.memberSvc c d i)) :
    Stage1.etcdMain.law c d bl i Addr lm none (Stage1.memberSvc c d i) L cv lvl prog argsSl ig σ0 high :=
  Stage1.etcdMain_linked c d bl i Addr hp L hL ht none false _
    (Stage1.servedAs_plain c d i hp.env L ht (by have := hp.steps; unfold etcdSteps at this; omega) none false) cv lvl prog argsSl ig σ0 high hlaws

/-- **A deployment with a maintenance client** (auth off), at the members' KV floors `kf`: the table of `maintAddrAt`.

**Not yet meaningful**: `MainLaws` contains `storeTracing.law`, which is false (it stores to a variable whose package fact makes it read-only), so the
hypotheses cannot be met until the `EnableTracing` conversion. -/
theorem Stage1.etcdMain_maint (Addr : IProp etcdDistGF) [Persistent Addr] {lm : lease.Mode} (hp : Stage1.MainPremises c d bl i lm)
    (ha : d.cfg.auth = false) (kf : w64 → Option GName)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (cv : server.Config) (lvl prog : GoString) (argsSl : GoSlice) (ig : GoString → IProp etcdDistGF) (σ0 : GMap GoString Bool)
    (high : List EntryModel)
    (hlaws : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      etcdmain.MainLaws (GF := etcdDistGF) (hG := hG) (Stage1.maintSvc c d i kf)) :
    Stage1.etcdMain.law c d bl i Addr lm (kf (memberIdD d i)) (Stage1.maintSvc c d i kf) L cv lvl prog argsSl ig σ0 high :=
  Stage1.etcdMain_linked c d bl i Addr hp L hL ht _ false _
    (Stage1.servedAs_maint c d bl i hp.env hp.start L ht (by have := hp.steps; unfold etcdSteps at this; omega) ha kf) cv lvl prog argsSl ig σ0 high hlaws

/-- **A deployment with one voter `id` and a backup client** (auth off), at the members' KV floors `kf`: the table of `snapshotAddrAt`.

**Not yet meaningful**: `MainLaws` contains `storeTracing.law`, which is false (it stores to a variable whose package fact makes it read-only), so the
hypotheses cannot be met until the `EnableTracing` conversion. -/
theorem Stage1.etcdMain_snapshot (Addr : IProp etcdDistGF) [Persistent Addr] {lm : lease.Mode} (hp : Stage1.MainPremises c d bl i lm)
    (ha : d.cfg.auth = false) (kf : w64 → Option GName) (h : backend.SnapshotPipe.eligible c.γ)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (digest : List w8 → List w8) (hashState : GoInterfaceOk → List w8 → IProp etcdDistGF)
    (hNew : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; backend.SnapshotPipe.hashFactory hashState digest)
    (hdigest : ∀ bs, (digest bs).length = 32)
    (cv : server.Config) (lvl prog : GoString) (argsSl : GoSlice) (ig : GoString → IProp etcdDistGF) (σ0 : GMap GoString Bool)
    (high : List EntryModel)
    (hlaws : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      etcdmain.MainLaws (GF := etcdDistGF) (hG := hG) (snapshotSvc kf c (memberIdD d i) digest)) :
    Stage1.etcdMain.law c d bl i Addr lm (kf (memberIdD d i)) (snapshotSvc kf c (memberIdD d i) digest) L cv lvl prog argsSl ig σ0 high :=
  Stage1.etcdMain_linked c d bl i Addr hp L hL ht _ true _
    (Stage1.servedAs_snapshot c d bl i hp.env hp.start L ht (by have := hp.steps; unfold etcdSteps at this; omega) ha kf h digest hashState hNew hdigest)
    cv lvl prog argsSl ig σ0 high hlaws

end member

end etcd_dist.Skel
end Perennial.EtcdGrove

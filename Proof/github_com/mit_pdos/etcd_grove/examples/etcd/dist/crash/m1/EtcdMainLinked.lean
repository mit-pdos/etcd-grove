/-
**etcd's real `main`, at a deployment's member, crash included** (p2-su-start, 2026-12-25; Lean-first, no Rocq counterpart).

`Stage1.etcdMain_linked`: from the member's crash invariant (`Robust.memberGenR`, what every generation of the crash theorems starts from), the call
`etcdmain.Main(args)` is safe and never returns, and a crash at any time leaves the crash invariant of the next generation. `args` is the program's name
and the member's flags (`mainArgs`, the text of `server.Args`) without a metrics address.

**What it is worth today: nothing can use it yet.** One of its Go hypotheses, `etcdmain.MainLaws.fdLimit` (`runtime.FDLimit.lawBound`), is false of the trusted model
of `FDLimit`, whose limit is any 64-bit number (`etcdmain/StartEtcdLinked.lean`). The theorem is vacuous until that model is bounded. A second one,
`storeTracing`, has no proof while grpc's package fact keeps `grpc.EnableTracing` read-only: `startEtcdOrProxyV2` stores to that variable, and a store needs its
full points-to. What the theorem shows is that the pieces proved so far fit together, and it lists what is left:

* `etcdmain.MainLaws`: the Go functions with no proof, or with a trust-boundary spec that is not proved;
* `Stage1.wrapperGives`: what the Go wrapper around `etcdmain.Main` checks or initializes, and nothing in etcd does;
* the premises that `Stage1.liveLaws` and the crash theorems have already (`WellFormed`, `EtcdEnv`, the names of the start, the bounds of adequacy);
* the rows of the precondition, each with a comment that says who gives it.

Linking tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberStartLinked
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

/-- **The Go laws that `etcdmain.Main` still rests on.** `Ap`: the right to listen on the peer URLs; the client listener is at `la`, with protocols `P`, `Q`; `Lp`:
a peer listener; `U`, `V`, `W`: the server started, its peers served, its clients served; `Ret`: what `startEtcd` returns. -/
structure etcdmain.MainLaws (Ap : List _root_.Perennial.net.url.URL → IProp GF) (la : GoString) (P Q : GoString → Proto GF)
    (Lp : GoInterface → IProp GF) (U V W : Loc → IProp GF) (Ret : Loc → Loc → Loc → GoInterface → IProp GF) : Prop where
  /-- **False today** of the trusted model of `FDLimit` (see the file header). -/
  fdLimit : runtime.FDLimit.lawBound (GF := GF) (hG := hG)
  /- parts of etcd's start with no proof yet -/
  peerListeners : embed.configurePeerListeners.law (GF := GF) (hG := hG) Ap Lp
  closeEarly : embed.Etcd.Close.lawEarly (GF := GF) (hG := hG) Lp
  servePeers : embed.Etcd.servePeers.law (GF := GF) (hG := hG) Lp U V
  serveClients : embed.Etcd.serveClients.law (GF := GF) (hG := hG) (fun l => lisServe l (netAccepted la P Q)) V W
  afterStart : etcdmain.afterStart.law (GF := GF) (hG := hG) Ret
  registerInterrupt : osutil.RegisterInterruptHandler.law (GF := GF) (hG := hG)
  stopNotify : EtcdServer.StopNotify.law (GF := GF) (hG := hG)
  /-- **Not provable today**: it stores to a variable that grpc's package fact keeps read-only (see the file header). -/
  storeTracing : etcdmain.storeTracing.law (GF := GF) (hG := hG)
  /- functions translated by name only, or facts that a package's initialization does not give -/
  selfCert : embed.Config.ClientSelfCert.law (GF := GF) (hG := hG)
  gitSHA : version.GitSHA.law (GF := GF) (hG := hG)
  gomaxprocs : runtime.GOMAXPROCS.law (GF := GF) (hG := hG)
  numCPU : runtime.NumCPU.law (GF := GF) (hG := hG)
  timeoutTransport : transport.NewTimeoutTransport.specReadable (GF := GF) (hG := hG)
  multiWriter : io.MultiWriter.spec (GF := GF) (hG := hG)
  lastIndexByte : strings.LastIndexByte.spec (GF := GF) (hG := hG)
  toUpper : strings.ToUpper.specAscii (GF := GF) (hG := hG)
  replaceAll : strings.ReplaceAll.specByte (GF := GF) (hG := hG)
  parseDuration : time.ParseDuration.spec (GF := GF) (hG := hG)
  parseIP : _root_.Perennial.net.ParseIP.spec (GF := GF) (hG := hG)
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

/-- What `startEtcd` returns at the member's flags, `W0` left by the serving goroutines. -/
def Stage1.memberRet (L : GooseLocalGS etcdDistGF) (cv : server.Config) (lvl : GoString) (W0 : Loc → IProp etcdDistGF)
    (ec stopped errc : Loc) (err : GoInterface) : IProp etcdDistGF :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(∃ r0 : embed.CfgRefs, etcdmain.startRet (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) (Stage1.memberFlags d cv)) (memberPick d)
    (errReadable (hG := hG)) (etcdmain.serving W0) ec stopped errc err)

/-- **`etcdmain.Main(args)` at member `i` of a well-formed deployment, in one generation `L` of its machine** (see the file header; **vacuous today**, because
`etcdmain.MainLaws.fdLimit` is false of the trusted model). After an update, two parts: the call is safe and never returns; and, whenever the machine
crashes, the next generation `L'` has the member's crash invariant again. -/
theorem Stage1.etcdMain_linked (Addr : IProp etcdDistGF) [Persistent Addr]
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
        (Stage1.memberRet d L cv lvl W0)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    (-- the member's crash invariant, and what the wrapper gives
     Robust.memberGenR (Stage1.memberI c d bl i) (memberClD c d bl) L ∗ Stage1.wrapperGives L ∗
     -- the program's start: `etcdmain` initialized (no proof yet of its initializer), its package state, its thread, and two package variables
     isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ∗ ownInitLb g σ0 ∗ threadTok ∗
     globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogLevel ↦□ lvl ∗ embed.ownRaftTimeouts ∗
     -- the arguments
     argsSl ↦*□ (prog :: (Stage1.memberFlags d cv).map fun a => flag.argText a.name a.text) ∗
     -- the member's place in the deployment, and what the clients have seen (as in the crash theorems)
     configRepr cv d i ∗ memberDistFacts c d bl i Addr ∗ monoListLbOwn (c.view d.cfg.auth).kv.rlog high ∗ authExpiryCap d.cfg.auth c.γk ∗
     (if lm = .revocable then spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)) else iprop(True)) ∗
     -- the right to listen on its two addresses
     Ap [httpURL cv.Peer'] ∗ lisAddrProto cv.Client' P Q
     ⊢ |={⊤}=>
      WP (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Main)) (Val #argsSl)) {{ _v, False }} ∗
      (∀ (L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist), ⌜L'.goose_go_local_context = lctx⌝ -∗ £ 1 -∗ crashed (hC := L.goose_crashGS) -∗
        Fs.crashRest etcdCQ (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
        idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗ Fs.osInv (L := L') ={⊤}=∗
        Robust.memberGenR (Stage1.memberI c d bl i) (memberClD c d bl) L')) := by
  have hcrash := (Stage1.liveLaws c d bl i Addr Hd hcret hb Henv hlx hprefix hs Hfips
    (fun L => CorruptionCheck.corruptLinks_law_holds (hG := ⟨G, atCtx L⟩)) pub).crash
  have hStart := fun γm ds => Stage1.serverStart_linked c d bl i Addr Hd hcret hb Henv hlx hprefix hs Hfips pub L hL γm ds high
  obtain ⟨l, hl⟩ : ∃ l, l = Stage1.dirLend c d bl i (Stage1.memberSpecs c d bl i Hd hcret hb Henv hlx hprefix hs Hfips) Hd := ⟨_, rfl⟩
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 30 - 1) := ⟨by rw [show threadBound etcdDistGF = _ from ht]; unfold etcdThreads; omega⟩
  iintro ⟨Hgen, Hwrap, #Hmain, Hown, Htok, #Hlvl, Hraft, #Hargs, #Hcfg, #Hdf, #Hhigh, #Hcap, Hsp, Hap, #Hac⟩
  iunfold Stage1.wrapperGives at Hwrap
  icases Hwrap with ⟨#Hpk, #Hpx, %henv⟩
  ihave %hcv : ⌜∃ m : Member, d.members[i]? = some m ∧ cv = configOf d m cv.Cluster'⌝ $$ []
  · iunfold configRepr at Hcfg
    icases Hcfg with ⟨%m, %h, -⟩
    ipureintro; exact ⟨m, h⟩
  obtain ⟨m, hm, hcv⟩ := hcv
  have hmem : m ∈ d.members := List.mem_of_getElem? hm
  imod Robust.memberGenL_start l L $$ Hgen with
    ⟨#Hcf, %γh, %γb, %γm, %ds, %x, %R, %qc, %D, %hD, #Hos, #Hsi, HD, Hrun, #Hslot, Htkh⟩
  imodintro
  isplitr [Htkh]
  · -- the call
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
    rw [← hl] at hmemS
    have hStartEtcd := embed.StartEtcd.wp_linked (GF := etcdDistGF) (hG := hG) Ap cv.Client' P Q Lp (errReadable (hG := hG))
      (Robust.memberBuiltRow (Stage1.memberI c d bl i) c d i lm d.cfg.auth true L γm ds high)
      (Robust.memberStartedRow c d i lm d.cfg.auth true (some (etcd_dist.server.liveDfAt L)) pub false L high) V (etcdmain.serving W0)
      errReadable_ne_nil (etcdmain.serving_memberID W0) (hStart γm ds) hlaws.peerListeners hlaws.selfCert hlaws.fdLimit hlaws.closeEarly
      hlaws.servePeers hlaws.serveClients hlaws.gomaxprocs hlaws.numCPU hlaws.gitSHA hlaws.parseDuration
    have hstart := etcdmain.startEtcd.wp_atArgs (GF := etcdDistGF) (hG := hG) Ap _ _ _ _
      (etcdmain.startEtcd.wp_linked Ap _ _ _ _ (etcdmain.serving_runs W0) hStartEtcd hlaws.registerInterrupt hlaws.stopNotify hlaws.parseIP hlaws.compact)
      _ lvl (Stage1.memberFlags d cv) (memberPick d) R qc D [httpURL cv.Peer'] (httpURL cv.Client') hmore hmemS
    have hMain := etcdmain.Main.wp_linked (GF := etcdDistGF) (hG := hG) _ _ lvl (Stage1.memberFlags d cv) R qc D
      (etcdmain.startEtcdOrProxyV2.wp_linked _ _ lvl (Stage1.memberFlags d cv) R qc D hlaws.storeTracing hstart hlaws.afterStart
        hlaws.multiWriter hlaws.lastIndexByte hlaws.toUpper hlaws.replaceAll hlaws.parseDuration hlaws.parseIP hlaws.sprintfEnabled hlaws.compact)
    iapply hMain argsSl prog _ g σ0 hargs hst (henv _ ⟨go!"VERSION", rfl⟩) (fun n _ _ => henv _ ⟨n.map flags.envByte, rfl⟩) hP hD
      $$ [HD Hraft Hown Hap Hrun Htok Hsp]
    · rw [hdir]
      iframe Hmain Hlvl
      isplitr
      · iExactEq Hos; rfl
      isplitr
      · iExactEq Hsi; rfl
      iframe HD Hraft Hown Hargs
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
  · -- the crash
    iintro %L' %V' %hL' Hlc Hcr Hrest Hic Hosi
    clear hlaws hStart
    obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
    simp only at hL
    subst hL
    iapply Robust.memberGenL_crash l hcrash ⟨fl, lc, nh, gs, th, cr⟩ L' V' rfl hL' γh γb γm x ds $$ Hcf Hslot Htkh Hlc Hcr Hrest Hic Hosi

end member

end etcd_dist.Skel
end Perennial.EtcdGrove

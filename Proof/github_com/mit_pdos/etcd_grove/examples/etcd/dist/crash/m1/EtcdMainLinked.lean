/-
**etcd's real `main`, at a deployment's member, crash included** (p2-su-start, 2026-12-25; Lean-first, no Rocq counterpart).

`Stage1.etcdMain_linked`: from the member's crash invariant (`Robust.memberGenR`, what every generation of the crash theorems starts from), the call
`etcdmain.Main(args)` is safe and never returns, and a crash at any time leaves the crash invariant of the next generation. `args` is the program's name
and the member's flags (`mainArgs`, the text of `server.Args`) without a metrics address.

**What it is worth today: nothing can use it yet.** One of its Go hypotheses, `etcdmain.MainLaws.storeTracing`, has no proof while grpc's package fact keeps `grpc.EnableTracing` read-only: `startEtcdOrProxyV2` stores to that variable, and a store needs its
full points-to. What the theorem shows is that the pieces proved so far fit together, and it lists what is left:

* `etcdmain.MainLaws`: the Go functions with no proof, or with a trust-boundary spec that is not proved, or not linked yet;
* `Stage1.wrapperGives`: what the Go wrapper around `etcdmain.Main` checks or initializes, and nothing in etcd does;
* the premises that `Stage1.liveLaws` and the crash theorems have already (`WellFormed`, `EtcdEnv`, the names of the start, the bounds of adequacy);
* the rows of the precondition, each with a comment that says who gives it.

Members with no KV floor (`startBoth`'s `none`), as in the crash theorems of clients that read and write.

Linking tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberStartLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberPeersLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberClientsLinked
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
  /-- `v3rpc.Server` with the options that `serveClients` passes: waits for `grpc.NewServer`'s trusted spec to take `KeepaliveParams`. -/
  v3rpcServer : v3rpc.Server.withMaintenanceOpts (GF := GF) (hG := hG) embed.clientOptOk (fun _ _ => iprop(True)) (fun _ _ _ => iprop(True))
  /-- What else serving the clients needs: `KeepaliveParams`, grpc's `Stop`, the preface, `http.Server.Serve` with no connection, and three handlers. -/
  serveClients : embed.ServeClientsLaws (GF := GF) (hG := hG) Svc
  /-- `signal.Notify` and what a signal may do: not decided. -/
  handleInterrupts : osutil.HandleInterrupts.law (GF := GF) (hG := hG)
  /-- `daemon.SdNotify`, by `NOTIFY_SOCKET`: not decided. -/
  notifySystemd : etcdmain.notifySystemd.law (GF := GF) (hG := hG)
  /-- **Not provable today**: it stores to a variable that grpc's package fact keeps read-only (see the file header). -/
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

/-- **`etcdmain.Main(args)` at member `i` of a well-formed deployment, in one generation `L` of its machine** (see the file header; **no use today**, because
`etcdmain.MainLaws.storeTracing` has no proof). After an update, two parts: the call is safe and never returns; and, whenever the machine
crashes, the next generation `L'` has the member's crash invariant again. -/
theorem Stage1.etcdMain_linked (Addr : IProp etcdDistGF) [Persistent Addr]
    (Hd : d.WellFormed) (hcret : c.γk.cret = cretOf d)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d)
    {lm : lease.Mode} (hlx : leaseModeOk d lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hs : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (cv : server.Config) (lvl prog : GoString) (argsSl : GoSlice) (g : GoString → IProp etcdDistGF) (σ0 : GMap GoString Bool)
    (high : List EntryModel)
    (hlaws : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      etcdmain.MainLaws (GF := etcdDistGF) (hG := hG) (Stage1.memberSvc c d i)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    (-- the member's crash invariant, and what the wrapper gives
     Robust.memberGenR (Stage1.memberI c d bl i) (memberClD c d bl) L ∗ Stage1.wrapperGives L ∗
     -- the program's start: `etcdmain` initialized (`etcdmain.wp_initialize'`), its package state, its thread, and a package variable
     isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ∗ ownInitLb g σ0 ∗ threadTok ∗
     globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogLevel ↦□ lvl ∗
     -- the arguments
     argsSl ↦*□ (prog :: (Stage1.memberFlags d cv).map fun a => flag.argText a.name a.text) ∗
     -- the member's place in the deployment, and what the clients have seen (as in the crash theorems)
     configRepr cv d i ∗ memberDistFacts c d bl i Addr ∗ monoListLbOwn (c.view d.cfg.auth).kv.rlog high ∗ authExpiryCap d.cfg.auth c.γk ∗
     (if lm = .revocable then spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)) else iprop(True)) ∗
     -- the right to listen on its client address (`memberDistFacts` has the peer address's protocol). The next row implies it, but only grpc's own
     -- modules can prove that: `grpcAddrAt` is sealed, and its law `grpcAddrAt_proto` does not name the protocols
     lisAddrProto cv.Client' (fun _ => grpcCliPI (Stage1.memberSvc c d i)) (fun _ => grpcSrvPI (Stage1.memberSvc c d i)) ∗
     -- its client address is the one its clients call
     etcdAddrAtW (Gg := hG.goose_globalGS) cv.Client' (c.view d.cfg.auth) none (memberIdD d i) ∗
     -- its generation's start of what the clients have seen (`memberBoth_alloc`, from the invariant of `etcd_dist`'s boot)
     startBoth d.cfg.auth none (c.view d.cfg.auth) (memberIdD d i) high ∗
     -- the program's rights to register promhttp's two metrics (`Stage1.metricsRights_of_reg`, `Stage1.regQsOk_promhttp`)
     embed.metricsRights (hG := hG)
     ⊢ |={⊤}=>
      WP (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Main)) (Val #argsSl)) {{ _v, False }} ∗
      (∀ (L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist), ⌜L'.goose_go_local_context = lctx⌝ -∗ £ 1 -∗ crashed (hC := L.goose_crashGS) -∗
        Fs.crashRest etcdCQ (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
        idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗ Fs.osInv (L := L') ={⊤}=∗
        Robust.memberGenR (Stage1.memberI c d bl i) (memberClD c d bl) L')) := by
  have hcrash := (Stage1.liveLaws c d bl i Addr Hd hcret hb Henv hlx hprefix hs Hfips
    (fun L => CorruptionCheck.corruptLinks_law_holds (hG := ⟨G, atCtx L⟩)) (server.needPub lm none)).crash
  have hStart := fun γm ds => Stage1.serverStart_linked c d bl i Addr Hd hcret hb Henv hlx hprefix hs Hfips (server.needPub lm none) L hL γm ds high
  obtain ⟨l, hl⟩ : ∃ l, l = Stage1.dirLend c d bl i (Stage1.memberSpecs c d bl i Hd hcret hb Henv hlx hprefix hs Hfips) Hd := ⟨_, rfl⟩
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
    have hStartEtcd := embed.StartEtcd.wp_linked (GF := etcdDistGF) (hG := hG) (Stage1.peerHttp c d L) m.peer cv.Client'
      (fun _ => grpcCliPI (Stage1.memberSvc c d i)) (fun _ => grpcSrvPI (Stage1.memberSvc c d i)) (Stage1.clientFrom c d i cv.Client' L high) (errReadable (hG := hG))
      (Robust.memberBuiltRow (Stage1.memberI c d bl i) c d i lm d.cfg.auth true L γm ds high)
      (Robust.memberStartedRow c d i lm d.cfg.auth true (some (etcd_dist.server.liveDfAt L)) (server.needPub lm none) false L high)
      (Robust.memberServedRow c d i lm d.cfg.auth true (some (etcd_dist.server.liveDfAt L)) (server.needPub lm none) false L high) (etcdmain.serving (fun _ => iprop(True)))
      errReadable_ne_nil (etcdmain.serving_memberID _) (hStart γm ds) (Robust.memberStartedRow_level1 c d i lm _ true _ (server.needPub lm none) false L high)
      (Robust.memberServedRow_level1 c d i lm _ true _ (server.needPub lm none) false L high)
      (Stage1.newPeerHandler_linked c d bl i Hd m hm d.cfg.auth hs Hmux true _ (server.needPub lm none) false L ht high)
      (Stage1.serveClients_linked c d bl i Henv hs _ false L ht (by unfold etcdSteps at hb; omega) cv.Client' high hlaws.v3rpcServer hlaws.serveClients)
      hlaws.gomaxprocs hlaws.numCPU
    have hstart := etcdmain.startEtcd.wp_atArgs (GF := etcdDistGF) (hG := hG) _ _ _ _ _
      (etcdmain.startEtcd.wp_linked _ _ _ _ _ (etcdmain.serving_runs _) hStartEtcd hlaws.compact)
      _ lvl (Stage1.memberFlags d cv) (memberPick d) R qc D [httpURL cv.Peer'] (httpURL cv.Client') hmore
      (etcdVerifyUnset_of_env (henv _ ⟨go!"VERIFY", rfl⟩)) hmemS
    have hMain := etcdmain.Main.wp_linked (GF := etcdDistGF) (hG := hG) _ _ lvl (Stage1.memberFlags d cv) R qc D
      (etcdmain.startEtcdOrProxyV2.wp_linked _ _ lvl (Stage1.memberFlags d cv) R qc D hlaws.storeTracing hstart
        (etcdmain.afterStart.wp_linked _ lvl _ (memberPick d) (fun r0 => (hst r0).2.1) hlaws.handleInterrupts hlaws.notifySystemd hlaws.urlsString)
        hlaws.sprintfEnabled hlaws.compact)
    iapply hMain argsSl prog _ g σ0 hargs hst (henv _ ⟨go!"VERSION", rfl⟩) (fun n _ _ => henv _ ⟨n.map flags.envByte, rfl⟩) hP hD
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

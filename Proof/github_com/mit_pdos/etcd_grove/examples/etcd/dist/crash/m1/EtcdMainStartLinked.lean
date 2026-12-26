/-
**The preconditions of `Stage1.etcdMain_boot` and `Stage1.etcdMain_run` can be met** (2026-12-25; Lean-first, no Rocq counterpart): a check that runs with
the build. Until 2026-12-25 a row of theirs contradicted two others, and nothing noticed. A row added to `Stage1.mainRows` breaks this file until it is
derived here, or named here with the reason.

`Stage1.mainRows_of_boot` is one derivation, from the crash boot's invariant (`Robust.memberPcViewAt` and a thread token, what the crash theorems have
before the program's first step) and what the initializers leave (`Stage1.initsGive`):

* the boot part's precondition, spent for `Stage1.mainBooted` and for what goes to the crash handler;
* the empty package state, for the initializers;
* then, given back what the initializers leave and the named rows (`Stage1.mainNamed`), all the rows of the run part, together.

`Stage1.initsGive_of_inits` gives what the initializers leave, by their own theorems, at the state of a deployed member's program. `Stage1.deployedRun` puts the three
together, and `Stage1.deployedMain.wp_of` and `Stage1.deployedStart.wp_of` check `Main.spec` and `startEtcdOrProxyV2.spec` at the same state.

**What it does not say.** The named rows are not derived, and nothing here shows that they can be had with the others; `DefaultLogLevel`'s has no theorem today.
And it covers the preconditions only. `Stage1.etcdMain_run` also takes `etcdmain.MainLaws`, nine laws of Go functions that have no proof here
(`EtcdMainLawsLinked.lean` checks their premises, not their truth).

**`main`'s store to `grpc.EnableTracing`** (#102) needs a package state in which no package that has made the variable read-only is initialized: `pkgInitOff grpcFixers`.
A deployed member has it, because `dist.server` and `etcdmain` import none of `grpcFixers` (`Stage1.server_pkgInit_off`, `etcdmain.pkgInit_off`: a package added to that list, or
an import of one, breaks them). `examples/lib/etcdstart`, which `dist.server` imports, could not be in the list (`Stage1.server_not_off`). The rule is A1 of #102.

Linking tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.EtcdMainLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MetricsRightsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainPkgTable
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.MainStartLinked
public import Proof.runtime.PkgInitExt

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

/-- **What the initializers leave**, those of the deployment server's package and of `etcdmain`, run from the empty package state: the package state at the
program's table `ig`, less grpc's fixers (`main` stores to `grpc.EnableTracing`), the facts of both packages, and the right to register promhttp's two metrics (`Stage1.initsGive_of_inits`). -/
abbrev Stage1.initsGive (L : GooseLocalGS etcdDistGF) (ig : GoString → IProp etcdDistGF) : IProp etcdDistGF :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(ownInitializing (pkgInitOff grpcFixers ig) ∗
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain ∗
    embed.metricsRights (hG := hG))

/-- **The named rows**, which the derivation takes from neither the boot nor the initializers. So the check is not a full one: that these can be had together
with the others is an argument for each of them, not a theorem. Who gives each:

* the environment: the wrapper, which returns at once if a proxy variable or a variable that starts with `ETCD_` is set. A machine whose environment is empty
  meets it (`fsRoots_env_unset`, `PremiseWitness.lean`);
* `DefaultLogLevel`: **no theorem gives it today**. `logutil`'s initializer allocates the variable with `"info"` and drops it, and nothing writes it again, but
  `logutil`'s package fact does not name it, so it is lost there (`etcdmain/MainStartLinked.lean`);
* the arguments: the program, which builds the slice;
* the configuration: the program's literal of the deployment (`server.ConfigOf`'s spec);
* the right to listen with grpc's protocols: it follows from the client address in `Addr` (`grpcAddrAt`), but `grpcAddrAt` is sealed and exports no such law. -/
abbrev Stage1.mainNamed (Svc : GrpcSvc etcdDistGF) (L : GooseLocalGS etcdDistGF) (cv : server.Config) (lvl prog : GoString) (argsSl : GoSlice) :
    IProp etcdDistGF :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop((http.noProxyEnv (hG := hG) ∗ ⌜∀ n : GoString, go!"ETCD_" <+: n → Fs.fsEnv (L := atCtx L) n = []⌝) ∗
    globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogLevel ↦□ lvl ∗
    argsSl ↦*□ (prog :: (Stage1.memberFlags d cv).map fun a => flag.argText a.name a.text) ∗
    configRepr cv d i ∗
    lisAddrProto cv.Client' (fun _ => grpcCliPI Svc) (fun _ => grpcSrvPI Svc))

/-- `dist.server` imports none of `grpcFixers`: its facts are the same at the table that says that those are not initialized. -/
theorem Stage1.server_pkgInit_off (L : GooseLocalGS etcdDistGF) [promreg_gs : prometheus.PromRegGS etcdDistGF] (ig : GoString → IProp etcdDistGF)
    (hsrv : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ig) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server (pkgInitOff grpcFixers ig) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have H : GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ig := hsrv
  show GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server (pkgInitOff grpcFixers ig)
  unfold grpcFixers; solve_pkg_init_off H

/-- **`Stage1.initsGive` at a deployed member's program**, from the initializers' theorems: `dist.server`'s and then `etcdmain`'s, from the empty package state
(what the crash boot has, `Stage1.mainRows_of_boot`). This is the state before the program ends its start: today's program gives the package state up right after
the initializers (`startOver`, `robust/ThmA.lean`), and one that calls `etcdmain.Main` must keep it.

The table is the program's (`server.withMain.getIsPkgInit`): every package of the two closures with its fact. `dist.server`'s closure has four packages more than `etcdmain`'s:
`dist.server`, `dist.deployment`, `etcdstart` and `primitive`. The fact of each is `True`, so they fix no variable. None of `grpcFixers` is in either
closure, so the state can say so.

**It becomes one initializer when the Go change lands**: `dist.server` will import `etcdmain`, whose initializer then runs inside `dist.server`'s. -/
theorem Stage1.initsGive_of_inits (L : GooseLocalGS etcdDistGF)
    (hfips : crypto.fips140.GodebugFips140Off) (hbinlog : Fs.fsEnv (L := atCtx L) go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (hhost : letI : GooseLocalGS etcdDistGF := atCtx L
      netutil.GetDefaultHost.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    {{ ownGoState (∅ : GMap GoString Bool) }}
      (server.initialize' #() ;; _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.initialize' #())
    {{ (ig : GoString → IProp etcdDistGF), RET #(); Stage1.initsGive L ig }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro %Φ Hgs HΦ
  iapply Stage1.wrapperInit_metricsRights L hfips hbinlog hhost
    (fun x => pkgInitOff grpcFixers (server.withMain.getIsPkgInit (GF := etcdDistGF) (hG := hG) (promreg_gs := x)))
    (fun x => Stage1.server_pkgInit_off (promreg_gs := x) L _ (server.withMain.getIsPkgInit_wf (GF := etcdDistGF) (hG := hG) (promreg_gs := x)).1)
    (fun x => etcdmain.pkgInit_off (hG := hG) (promreg_gs := x) _ (server.withMain.getIsPkgInit_wf (GF := etcdDistGF) (hG := hG) (promreg_gs := x)).2) $$ Hgs
  inext
  iintro ⟨⟨%x, Hown⟩, #Hsrv, #Hmain, Hmet⟩
  iapply HΦ $$ %_
  iunfold Stage1.initsGive
  iframe Hsrv Hmain Hmet
  iexact Hown

/-- **A table that says `etcdstart` is not initialized is no table of a deployed member's program**: with one, `dist.server`'s package fact is a contradiction.
So `etcdstart` cannot be one of `grpcFixers` as long as `dist.server` imports it: `main`'s precondition, at `pkgInitOff grpcFixers`, could not be met by a member. -/
theorem Stage1.server_not_off (L : GooseLocalGS etcdDistGF) (S : List GoString) (ig : GoString → IProp etcdDistGF)
    (hS : pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∈ S) [prometheus.PromRegGS etcdDistGF]
    (hsrv : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server (pkgInitOff S ig)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ⊢ False := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have he : GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart (pkgInitOff S ig) := hsrv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 := he.1
  have h2 := pkgInitOff_mem S ig _ hS
  iintro #Hp
  ihave #He : isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart $$ []
  · iPkgInit
  rw [← h1]
  iapply h2 $$ He

/-- **The preconditions of `Stage1.etcdMain_boot` and `Stage1.etcdMain_run`, all of them, from the crash boot and the initializers' result** (see the file
header). `hAddr`: the member's address fact has its client address serving `Svc`; it holds in each class of deployment (`Stage1.addr_plain`, `Stage1.addr_maint`,
`Stage1.addr_snapshot`). -/
theorem Stage1.mainRows_of_boot (Addr : IProp etcdDistGF) [Persistent Addr] {lm : lease.Mode} (hp : Stage1.MainPremises c d bl i lm)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx) (g : Option GName) (Svc : GrpcSvc etcdDistGF)
    (hAddr : Addr ⊢ ∃ σ : NetSlotGS, grpcAddrAt (Gg := G) (π := π) (σ := σ) (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).client Svc) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    Robust.memberPcViewAt (GF := etcdDistGF) (Stage1.memberI c d bl i) c d bl i g Addr L ∗ threadTok ⊢ |={⊤}=> ∃ high : List EntryModel,
      -- outside the run, for a crash
      Stage1.mainCrash c d bl i L ∗
      -- to the initializers
      ownGoState (∅ : GMap GoString Bool) ∗
      -- from the initializers, and the named rows: the run's precondition
      (∀ (ig : GoString → IProp etcdDistGF) (cv : server.Config) (lvl prog : GoString) (argsSl : GoSlice),
        Stage1.initsGive L ig -∗ Stage1.mainNamed d i Svc L cv lvl prog argsSl -∗
          Stage1.mainBooted hp L ∗ Stage1.mainRows c d bl i Addr lm g Svc L cv lvl prog argsSl ig ∅ high) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨HP, Htok⟩
  iunfold Robust.memberPcViewAt at HP
  icases HP with ⟨#Hcap, HP, Hauth, Hlease, Hkvf, Hsp⟩
  imod memberBoth_alloc d.cfg.auth g (c.view d.cfg.auth) (memberIdD d i) $$ [$Hauth $Hlease $Hkvf] with ⟨%high, #Hhigh, Hstart, -⟩
  iunfold Robust.memberPcRD at HP
  icases HP with ⟨Hpc, #Hdf⟩
  iunfold Robust.memberPcR at Hpc
  icases Hpc with ⟨Hg, Hgs⟩
  iunfold Robust.memberGenR at Hg
  icases Hg with ⟨#Hcf, Hg⟩
  ihave #Hkv : kvInv (GF := etcdDistGF) ⟨c.γ, [], W64 0⟩ c.γk $$ []
  · ihave #Hcf0 := Hcf
    iunfold etcdstart.clusterFacts at Hcf0
    icases Hcf0 with ⟨-, -, -, -, -, #Hkv, -⟩
    iExactEq Hkv; rfl
  imod spenderRest_open ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)) $$ [$Hkv $Hsp] with ⟨HrunS, -⟩
  imod Stage1.etcdMain_boot c d bl i hp L hL $$ [Hg] with ⟨Hb, Hcrash⟩
  · iunfold Robust.memberGenR; iframe Hcf Hg
  imodintro
  iexists high
  iframe Hcrash
  isplitl [Hgs]
  · iexact Hgs
  iintro %ig %cv %lvl %prog %argsSl ⟨Hown, #Hsrv, #Hmain, Hmet⟩ ⟨⟨#Hpx, %henv⟩, #Hlvl, #Hargs, #Hcfg, #Hlis⟩
  ihave %hcl : ⌜cv.Client' = (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).client⌝ $$ []
  · iunfold configRepr at Hcfg
    icases Hcfg with ⟨%m, %h, -⟩
    ipureintro
    rw [List.getD_eq_getElem?_getD, h.1, h.2]; rfl
  ihave Hown := (ownInitializing_lb (pkgInitOff grpcFixers ig)) $$ Hown
  iframe Hb
  iunfold Stage1.mainRows
  iframe Hown Htok Hstart Hmet Hlvl Hargs Hcfg Hdf Hhigh Hcap Hlis Hmain
  isplitr
  · iunfold Stage1.wrapperGives
    iframe Hsrv Hpx
    ipureintro; exact henv
  isplitl [HrunS]
  · split
    · iexact HrunS
    · itrivial
  rw [hcl]
  iapply hAddr
  iunfold memberDistFacts at Hdf
  icases Hdf with ⟨-, #HA, -⟩
  iexact HA

/-! ## `startEtcdOrProxyV2` and `Main` at a deployed member's state -/

/-- **`Main.spec`'s precondition at a deployed member**: the two initializers, then `Main(args)`, by its own spec (as `etcdmain.initMain.wp_of`, which runs
`etcdmain`'s initializer alone). Named: `DefaultLogLevel`'s row. The pure premises are those of the spec; `Stage1.etcdMain_run` has them of a member's flags. -/
theorem Stage1.deployedMain.wp_of (L : GooseLocalGS etcdDistGF)
    (hfips : crypto.fips140.GodebugFips140Off) (hbinlog : Fs.fsEnv (L := atCtx L) go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (hhost : letI : GooseLocalGS etcdDistGF := atCtx L
      netutil.GetDefaultHost.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (P : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config → IProp etcdDistGF) (F : IProp etcdDistGF)
    (lvl : GoString) (sets : List etcdmain.MainArg) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir) (argsSl : GoSlice) (prog dir : GoString)
    (wp_Main : letI : GooseLocalGS etcdDistGF := atCtx L
      etcdmain.Main.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) P F lvl sets R qc D)
    (hargs : ∀ a ∈ sets, a.ok)
    (hst : ∀ r0 : embed.CfgRefs, etcdmain.stateOk r0 (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) (sets.map (·.name)) ∧
      etcdmain.startOk (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) ∧ (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets).cfg.Dir' = dir)
    (hver : Fs.fsEnv (L := atCtx L) go!"ETCD_VERSION" = [])
    (henv : ∀ n ∈ etcdmain.mainNames, n ∉ sets.map (·.name) → Fs.fsEnv (L := atCtx L) (flags.envName go!"ETCD" n) = [])
    (hP : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      ∀ (r0 : embed.CfgRefs) (r : embed.ParsedRefs), etcdmain.keepsRefs r0 r → (r.logOutputs ↦* [go!"default"] ∗
        r.loggerMu ↦ (zeroValDef : _root_.Perennial.sync.RWMutex) : IProp etcdDistGF) ⊢
          P (etcdmain.parsedCfg (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) r))
    (hproxy : D.hasProxy = false) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    {{ ownGoState (∅ : GMap GoString Bool) ∗
        -- about no package
        Fs.osInv ∗ Fs.osSharedInv R ∗ D.own R dir qc ∗ F ∗ argsSl ↦*□ (prog :: sets.map fun a => flag.argText a.name a.text) }}
      (server.initialize' #() ;; _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.initialize' #())
    {{ RET #();
        -- the named row
        globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogLevel ↦□ lvl -∗
        WP (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Main)) (Val #argsSl)) {{ _v, False }} }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro %Φ ⟨Hgs, Hos, HR, HD, HF, Hargs⟩ HΦ
  iapply Stage1.initsGive_of_inits L hfips hbinlog hhost $$ Hgs
  inext
  iintro %ig ⟨Hown, #Hsrv, #Hmain, -⟩
  ihave Hown := (ownInitializing_lb (pkgInitOff grpcFixers ig)) $$ Hown
  iapply HΦ
  iintro #Hlvl
  iapply wp_Main argsSl prog dir ig ∅ hargs hst hver henv hP hproxy $$ [Hown Hos HR HD HF Hargs]
  · iframe Hown Hos HR HD HF Hargs; iframe #
  inext
  iintro %v Hv
  iexact Hv

/-- **`startEtcdOrProxyV2.spec`'s precondition at a deployed member**, in the same way. Named: `DefaultLogLevel`'s row. The pure premises are those of the spec; `Stage1.etcdMain_run` has them of a member's flags. -/
theorem Stage1.deployedStart.wp_of (L : GooseLocalGS etcdDistGF)
    (hfips : crypto.fips140.GodebugFips140Off) (hbinlog : Fs.fsEnv (L := atCtx L) go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (hhost : letI : GooseLocalGS etcdDistGF := atCtx L
      netutil.GetDefaultHost.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (P : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config → IProp etcdDistGF) (F : IProp etcdDistGF)
    (lvl : GoString) (sets : List etcdmain.MainArg) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir) (argsSl : GoSlice) (prog dir : GoString)
    (wp_startEtcdOrProxyV2 : letI : GooseLocalGS etcdDistGF := atCtx L
      etcdmain.startEtcdOrProxyV2.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) P F lvl sets R qc D)
    (hargs : ∀ a ∈ sets, a.ok)
    (hst : ∀ r0 : embed.CfgRefs, etcdmain.stateOk r0 (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) (sets.map (·.name)) ∧
      etcdmain.startOk (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) ∧ (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets).cfg.Dir' = dir)
    (hver : Fs.fsEnv (L := atCtx L) go!"ETCD_VERSION" = [])
    (henv : ∀ n ∈ etcdmain.mainNames, n ∉ sets.map (·.name) → Fs.fsEnv (L := atCtx L) (flags.envName go!"ETCD" n) = [])
    (hP : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      ∀ (r0 : embed.CfgRefs) (r : embed.ParsedRefs), etcdmain.keepsRefs r0 r → (r.logOutputs ↦* [go!"default"] ∗
        r.loggerMu ↦ (zeroValDef : _root_.Perennial.sync.RWMutex) : IProp etcdDistGF) ⊢
          P (etcdmain.parsedCfg (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) sets) r))
    (hproxy : D.hasProxy = false) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    {{ ownGoState (∅ : GMap GoString Bool) ∗
        -- about no package
        Fs.osInv ∗ Fs.osSharedInv R ∗ D.own R dir qc ∗ F ∗ argsSl ↦*□ (prog :: sets.map fun a => flag.argText a.name a.text) }}
      (server.initialize' #() ;; _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.initialize' #())
    {{ RET #();
        -- the named row
        globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogLevel ↦□ lvl -∗
        WP (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.startEtcdOrProxyV2)) (Val #argsSl)) {{ _v, False }} }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro %Φ ⟨Hgs, Hos, HR, HD, HF, Hargs⟩ HΦ
  iapply Stage1.initsGive_of_inits L hfips hbinlog hhost $$ Hgs
  inext
  iintro %ig ⟨Hown, #Hsrv, #Hmain, -⟩
  ihave Hown := (ownInitializing_lb (pkgInitOff grpcFixers ig)) $$ Hown
  iapply HΦ
  iintro #Hlvl
  iapply wp_startEtcdOrProxyV2 argsSl prog dir ig ∅ hargs hst hver henv hP hproxy $$ [Hown Hos HR HD HF Hargs]
  · iframe Hown Hos HR HD HF Hargs; iframe #
  inext
  iintro %v Hv
  iexact Hv

/-! ## The whole of it -/

/-- **`Stage1.etcdMain_boot`, the two initializers, `Stage1.etcdMain_run`, at a deployed member**: from the crash boot's invariant, the initializers run and
leave a state in which `etcdmain.Main(args)` is safe, given the named rows.

Still open: the nine laws of `etcdmain.MainLaws` (each checked against this state in `EtcdMainLawsLinked.lean`), and the named rows of `Stage1.mainNamed`. -/
theorem Stage1.deployedRun (Addr : IProp etcdDistGF) [Persistent Addr] {lm : lease.Mode} (hp : Stage1.MainPremises c d bl i lm)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (g : Option GName) (backup : Bool) (Svc : GrpcSvc etcdDistGF) (hS : Stage1.ServedAs c d i g backup Svc L)
    (hAddr : Addr ⊢ ∃ σ : NetSlotGS, grpcAddrAt (Gg := G) (π := π) (σ := σ) (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).client Svc)
    (hbinlog : Fs.fsEnv (L := atCtx L) go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (hhost : letI : GooseLocalGS etcdDistGF := atCtx L
      netutil.GetDefaultHost.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (laws : letI : GooseLocalGS etcdDistGF := atCtx L
      etcdmain.MainLaws (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) Svc) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    Robust.memberPcViewAt (GF := etcdDistGF) (Stage1.memberI c d bl i) c d bl i g Addr L ∗ threadTok ⊢ |={⊤}=>
      Stage1.mainCrash c d bl i L ∗
      WP (Seq (App (Val server.initialize') (Val #())) (App (Val _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.initialize') (Val #())))
        {{ v, ⌜v = #()⌝ ∗ ∀ (cv : server.Config) (lvl prog : GoString) (argsSl : GoSlice), Stage1.mainNamed d i Svc L cv lvl prog argsSl -∗
          WP (App (Val (@! _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Main)) (Val #argsSl)) {{ _v, False }} }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro H
  imod Stage1.mainRows_of_boot c d bl i Addr hp L hL g Svc hAddr $$ H with ⟨%high, Hcrash, Hgs, Hrows⟩
  imodintro
  iframe Hcrash
  iapply Stage1.initsGive_of_inits L hp.fips hbinlog hhost $$ Hgs
  inext
  iintro %ig Hinit
  isplitr
  · itrivial
  iintro %cv %lvl %prog %argsSl Hnamed
  iapply Stage1.etcdMain_run c d bl i Addr hp L hL ht g backup Svc hS cv lvl prog argsSl ig ∅ high laws
  iapply Hrows $$ Hinit Hnamed

/-! ## `hAddr`, in each class of deployment -/

/-- No maintenance client: the address fact of `memberAddrD`. -/
theorem Stage1.addr_plain : memberAddrD (GF := etcdDistGF) c d i ⊢
    ∃ σ : NetSlotGS, grpcAddrAt (Gg := G) (π := π) (σ := σ) (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).client (Stage1.memberSvc c d i) := by
  refine (withHealth_addr d noFloor (fun c a mid => etcdAddrAtW (Gg := G) (GF := etcdDistGF) a (c.view d.cfg.auth) none mid) c _ _).trans ?_
  unfold etcdAddrAtW; exact .rfl

/-- A maintenance client. -/
theorem Stage1.addr_maint (kf : w64 → Option GName) :
    withHealth d kf (maintAddrAt (GF := etcdDistGF) (G := G) kf) c (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).client (memberIdD d i) ⊢
    ∃ σ : NetSlotGS, grpcAddrAt (Gg := G) (π := π) (σ := σ) (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).client (Stage1.maintSvc c d i kf) := by
  refine (withHealth_addr d _ _ c _ _).trans ?_
  unfold maintAddrAt etcdAddrAtMaintW; exact .rfl

/-- One voter and a backup client. -/
theorem Stage1.addr_snapshot (kf : w64 → Option GName) (digest : List w8 → List w8) :
    withHealth d kf (fun c a mid => snapshotAddrAt (GF := etcdDistGF) (G := G) kf c a mid digest) c (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).client (memberIdD d i) ⊢
    ∃ σ : NetSlotGS, grpcAddrAt (Gg := G) (π := π) (σ := σ) (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).client (snapshotSvc kf c (memberIdD d i) digest) := by
  refine (withHealth_addr d _ _ c _ _).trans ?_
  unfold snapshotAddrAt; exact .rfl

end member

end Perennial.EtcdGrove.etcd_dist.Skel

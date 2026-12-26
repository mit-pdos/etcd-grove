/-
**The preconditions of `Stage1.etcdMain_boot` and `Stage1.etcdMain_run` can be met** (2026-12-25; Lean-first, no Rocq counterpart): a check that runs with
the build. Until 2026-12-25 a row of theirs contradicted two others, and nothing noticed. A row added to `Stage1.mainRows` breaks this file until it is
derived here, or named here with the reason.

`Stage1.mainRows_of_boot` is one derivation, from the crash boot's invariant (`Robust.memberPcViewAt` and a thread token, what the crash theorems have
before the program's first step) and what the initializers leave (`Stage1.initsGive`):

* the boot part's precondition, spent for `Stage1.mainBooted` and for what goes to the crash handler;
* the empty package state, for the initializers;
* then, given back what the initializers leave and the named rows (`Stage1.mainNamed`), all the rows of the run part, together.

`Stage1.initsGive_of_inits` gives what the initializers leave, by their own theorems, at the state of a deployed member's program.

**What it does not say.** The named rows are not derived, and nothing here shows that they can be had with the others; `DefaultLogLevel`'s has no theorem today.
And it covers the preconditions only. `Stage1.etcdMain_run` also takes `etcdmain.MainLaws`, laws of Go functions, and one of them,
`etcdmain.storeTracing.law`, **is false today**: with grpc's package fact, which has `grpc.EnableTracing` read-only, a store to it makes every
postcondition provable (`notes/real-startup-plan.md`, "Can the start's statements be met?"). So `Stage1.etcdMain_run` still says nothing of a program.

Linking tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.EtcdMainLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.InitLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.InitLinked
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

section inits
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- `wp_init_of_resL`, the list form kept after the call. -/
private theorem wp_init_of_resL_keep (g : GoString → IProp GF) (l : List (GoString × IProp GF)) (R : IProp GF)
    (hR : R ⊢ [∗list] e ∈ l, e.2) (v : val) (Q : IProp GF)
    (H : {{ ownInitResL g l }} (App (Val v) (Val #())) {{ RET #(); ownInitResL g l ∗ Q }}) :
    {{ ownInitializing g ∗ R }} (App (Val v) (Val #())) {{ RET #(); ownInitResL g l ∗ Q }} := by
  iintro %Φ ⟨Hown, HR⟩ HΦ
  ihave HR := hR $$ HR
  rw [ownInitializing_unseal]
  unfold ownInitializingDef
  icases Hown with ⟨%σ, Hg, #Hi⟩
  iapply H $$ [Hg HR] HΦ
  unfold ownInitResL initsOk
  iexists σ
  iframe Hg
  isplitl []
  · imodintro; iexact Hi
  · unfold initResL
    iapply BigSepL.bigSepL_mono_of_forall (fun {_ e} => ?_) $$ HR
    unfold initRes
    split
    · iintro -; itrivial
    · iintro H; iexact H

private theorem ownInitResL_initializing (g : GoString → IProp GF) (l : List (GoString × IProp GF)) :
    ownInitResL g l ⊢ ownInitializing g := by
  rw [ownInitializing_unseal]
  unfold ownInitializingDef ownInitResL initsOk
  iintro ⟨%σ, Hg, #Hi, -⟩
  iexists σ
  iframe Hg
  imodintro; iexact Hi

end inits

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
program's table `ig`, and the facts of both packages (`Stage1.initsGive_of_inits`). -/
abbrev Stage1.initsGive (L : GooseLocalGS etcdDistGF) (ig : GoString → IProp etcdDistGF) : IProp etcdDistGF :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(ownInitializing ig ∗
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain)

/-- **The named rows**, which the derivation takes from neither the boot nor the initializers. So the check is not a full one: that these can be had together
with the others is an argument for each of them, not a theorem. Who gives each:

* the environment: the wrapper, which returns at once if a proxy variable or a variable that starts with `ETCD_` is set. A machine whose environment is empty
  meets it (`fsRoots_env_unset`, `PremiseWitness.lean`);
* `DefaultLogLevel`: **no theorem gives it today**. `logutil`'s initializer allocates the variable with `"info"` and drops it, and nothing writes it again, but
  `logutil`'s package fact does not name it, so it is lost there (`etcdmain/MainStartLinked.lean`);
* the arguments: the program, which builds the slice;
* the configuration: the program's literal of the deployment (`server.ConfigOf`'s spec);
* the right to listen with grpc's protocols: it follows from the client address in `Addr` (`grpcAddrAt`), but `grpcAddrAt` is sealed and exports no such law;
* the right to register promhttp's two metrics, the only one that is not persistent: the program chooses the registry's name with promhttp's names free
  (`Stage1.regKeys_allocPromhttp`), and prometheus's fact at that name exists while the initializers run, but their theorems leave it out. -/
abbrev Stage1.mainNamed (Svc : GrpcSvc etcdDistGF) (L : GooseLocalGS etcdDistGF) (cv : server.Config) (lvl prog : GoString) (argsSl : GoSlice) :
    IProp etcdDistGF :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop((http.noProxyEnv (hG := hG) ∗ ⌜∀ n : GoString, go!"ETCD_" <+: n → Fs.fsEnv (L := atCtx L) n = []⌝) ∗
    globalAddr _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.DefaultLogLevel ↦□ lvl ∗
    argsSl ↦*□ (prog :: (Stage1.memberFlags d cv).map fun a => flag.argText a.name a.text) ∗
    configRepr cv d i ∗
    lisAddrProto cv.Client' (fun _ => grpcCliPI Svc) (fun _ => grpcSrvPI Svc) ∗
    embed.metricsRights (hG := hG))

/-- The packages of the deployment server that register metrics are among `etcdmain`'s. -/
private theorem serverRegQs_sub : server.regQs.Sublist _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.regQs :=
  .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ .slnil)))))))))))))))

/-- **`Stage1.initsGive`, from the initializers**: `dist.server`'s and then `etcdmain`'s, from the empty package state and the rights to register the metrics of
their packages. It is the state of a deployed member's program: `dist.server` imports `etcdstart`, whose initializer has run in it. So a row that needs a package
of that closure to be uninitialized cannot be met there (`Stage1.server_not_off`), and `ig` must be a table with all their facts. In the program to come `dist.server` imports `etcdmain`
and its initializer runs inside `dist.server`'s; what is left is the same. -/
theorem Stage1.initsGive_of_inits (L : GooseLocalGS etcdDistGF) [prometheus.PromRegGS etcdDistGF]
    (hfips : crypto.fips140.GodebugFips140Off) (hbinlog : Fs.fsEnv (L := atCtx L) go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (hhost : letI : GooseLocalGS etcdDistGF := atCtx L
      netutil.GetDefaultHost.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (ig : GoString → IProp etcdDistGF)
    (hsrv : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      GetIsPkgInitProp pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ig)
    (hmain : letI : GooseLocalGS etcdDistGF := atCtx L
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      GetIsPkgInitProp pkg_id.go_etcd_io.etcd.server.v3.etcdmain ig) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    {{ ownGoState (∅ : GMap GoString Bool) ∗
        prometheus.regsFree (GF := etcdDistGF) _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.regQs }}
      (server.initialize' #() ;; _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.initialize' #())
    {{ RET #(); Stage1.initsGive L ig }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro %Φ ⟨Hgs, Hregs⟩ HΦ
  ihave Hown := ownInitializing_of_empty ig $$ Hgs
  -- the list form, for the rights that `etcdmain`'s initializer still needs after `dist.server`'s
  wp_bind (App (Val server.initialize') _)
  iapply wp_init_of_resL_keep ig _ _ (regsFree_regResL (GF := etcdDistGF) _) _ _
    (initResL_sub ig (regResL (GF := etcdDistGF) _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.regQs) (regResL (GF := etcdDistGF) server.regQs)
      (List.Sublist.map _ serverRegQs_sub) _ _ (server.wp_initialize'_res hfips hbinlog ig hsrv)) $$ [$Hown $Hregs]
  inext
  iintro ⟨Hown, #Hsrv⟩
  wp_pures
  iapply _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.wp_initialize'_res hfips hbinlog hhost ig hmain $$ Hown
  inext
  iintro ⟨Hown, #Hmain⟩
  iapply HΦ
  iunfold Stage1.initsGive
  iframe Hsrv Hmain
  iapply ownInitResL_initializing ig _ $$ Hown

/-- **A table that says `etcdstart` is not initialized is no table of a deployed member's program**: with one, `dist.server`'s package fact is a contradiction.
So a precondition of `main` that takes the package state at such a table (`pkgInitOff S`, as a store to `grpc.EnableTracing` would need of the packages that
make the variable read-only) cannot be met by a member as long as `dist.server` imports `etcdstart`. -/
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
  iintro %ig %cv %lvl %prog %argsSl ⟨Hown, #Hsrv, #Hmain⟩ ⟨⟨#Hpx, %henv⟩, #Hlvl, #Hargs, #Hcfg, #Hlis, Hmet⟩
  ihave %hcl : ⌜cv.Client' = (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).client⌝ $$ []
  · iunfold configRepr at Hcfg
    icases Hcfg with ⟨%m, %h, -⟩
    ipureintro
    rw [List.getD_eq_getElem?_getD, h.1, h.2]; rfl
  ihave Hown := (ownInitializing_lb ig) $$ Hown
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

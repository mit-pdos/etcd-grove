/- Lean-first (no Rocq counterpart).

# `EtcdBootC`'s member part (etcd_safe §5.2, S0 statements)

`plans/etcd-safe-restart-design.md` §4.2-4.5. **Statements only** (S0, 2026-11-26): definitions, one law
(`memberFirst_of_share.law`, P3's) and two theorems, `member_crash_boot` (P4's, proved over named hypotheses, P4-34)
and, until A-1, `etcdBootCOff_holds` (A's; now `EtcdBootCOff.lean`). Nothing here is reached by a result.

(Ported to `lean` 2026-12-01, `notes/etcd-crash-t7.md`: `memberDistFacts`, `memberPcD` and their pieces moved
verbatim to `ClusterStartC.lean`, so that the crash cluster start's statement imports no crash law; listed here
for the reading order.)

* `memberDistFacts c d i` (persistent): what a member's generations take of the start besides `memberGen`: every
  member's peer address set to the cluster's raft protocol (`peerAddrFactsAt`, from which the member builds
  `NewServer`'s `netHttpOk`, `netHttpOk_of_facts`, #84 S4) and the member's client address set to serve etcd's table at the cluster's view
  (`etcdAddrAt`, `Serve_dist`'s and `Serve_distR`'s). Global ghost state: every generation has them.
* `memberPcD c d boot i L` (design §4.2's `Pc i L`): `memberPc` at the start's names and the member's data
  directory, with `memberDistFacts`.
* `memberFirst_of_share.law` (P3): the start's share of member `i`, the file extension's start resources of its
  machine and the empty package state give the first generation's `memberPcD`.
* `member_crash_boot` (P4): member `i`'s boot program is safe in every generation from `memberPcD`, over P3's
  `memberGen_boot.law`, P5's `memberStop.law` and the crash law at the keep with the stopped case
  (`memberGenS_crash_law_holds`, P6).
* `EtcdBootCAt P` (A): `EtcdBootC` at the deployments of a class; its proof for the class (`etcdBootCOff_holds`,
  `EtcdBootCOff.lean`, over the open laws) is for the class `etcd_safe` closes first: auth off, lease mode `.none`, no auto-compactor (`sint.Z d.cfg.retention = 0`, the restart specs' scope:
  `NewServer.specC`'s `AutoCompactionRetention = 0`, `memberRestartFacts`' lease mode `.none`); since the `cmp` removal's
  A2 (2026-12-06; until then no compaction mode) compacting clients (kind 3) are in it.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.featureGate
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__OverrideDefault
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberBoot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.ClusterStartC
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentClass
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberKeepSlot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberSlotAlloc
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerArm
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MemberDirLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CrashInterim
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootFirstK
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeDistCanonical
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.AdequacyMember
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentRun
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ExistBeforeGenFreshLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptRows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.HashKVMemberSrc

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

/-- (hNS H7, G-C1) The WAL invariant's namespace is in the boot's mask (`srvKeepFirst_alloc`'s raise of the WAL
row's view). -/
theorem walN_sub_bootMask :
    (↑WalFs.walN : CoPset) ⊆ ⊤ \ ↑memberCrash.memberGenN := by
  unfold WalFs.walN memberCrash.memberGenN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h' => ndot_ne_disjoint nroot
    (by decide : "walfs" ≠ "memberGenSlot") p ⟨hp, h'⟩⟩

section lessorAlloc
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [GoLocalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- `lease.lessorSlot_alloc` at a heap's update (P4-18): stated outside `section crash`, whose local instance
`GooseGlobalGS.gooseInvGS` makes the lemma's update not match a `HeapGS`'s goal there. -/
theorem lessorSlot_allocH :
    ⊢ |={⊤}=> ∃ γl : GName, ⌜γl ∉ ([] : List GName)⌝ ∗
      ghostMapAuth (GF := GF) γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗
      lease.lessorSlot (Gg := hG.goose_globalGS) γl :=
  lease.lessorSlot_alloc (Gg := hG.goose_globalGS) ⊤ []

end lessorAlloc

/-! ## The first generation, the member's crash boot, and `EtcdBootC` by class -/

section crash

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

open BootGoD in
/-- (P4-34) **The deployment's facts `bootstrap.specCrashContract` takes** (with `BootGoD.go`'s), at the cluster's peers `distPs d`, its
bootstrap log and the directory `dirD d`, for a member id `id` of the deployment. -/
theorem crashLawFacts_dist {d : Deployment} (Hd : d.WellFormed) (boot : List LogEntry) (Hbf : BootFacts d boot)
    (id : w64) (hid : id ∈ d.ids) :
    distPs d ≠ [] ∧ (distPs d).Nodup ∧ W64 0 ∉ distPs d ∧ id ∈ distPs d ∧
      srvBootLogOk (distPs d) (LogEntry.toEntries boot 0) ∧
      (∀ f ∈ distPs d, ((memBoot (LogEntry.toEntries boot 0)).lookup f).map apply.MemberM.peerURLs =
        some (dirD d f)) := by
  have hp := distPs_perm Hd
  have hid' : id ∈ distPs d := hp.mem_iff.2 hid
  have hU := distURLs_initOf d
  refine ⟨List.ne_nil_of_mem hid', hp.nodup_iff.2 Hd.idsNodup.1, fun h0 => ?_, hid',
    srvBootLogOk_of_BootLog _ _ _ Hbf.boot, fun f hf => ?_⟩
  · exact (initMapOk Hd hU).2.1 ((entryIds_perm Hd hU).mem_iff.2 (hp.mem_iff.1 h0))
  · have hbl : BootLog (bootGo.ps (distURLs d) d.token) (bootGo.ctxs (distURLs d) d.token) boot := by
      rw [ps_eq Hd hU, ctxs_eq Hd hU]; exact Hbf.boot
    rw [memBoot_bootLog _ _ boot (urlsPlain Hd hU) (namesPlain Hd hU) hbl, ← dir_eq Hd hU]
    rw [← ps_eq Hd hU] at hf
    unfold bootGo.ps at hf
    obtain ⟨mm, hmm, rfl⟩ := List.mem_map.1 hf
    have hnd : (bootGo.ps (distURLs d) d.token).Nodup := members_ids_nodup Hd hU
    rw [show (bootGo.memMap (distURLs d) d.token).lookup mm.id = some mm from
      bootGo.memMap_lookup _ _ hnd mm hmm]
    unfold bootGo.dir
    rw [find?_id _ (members_ids_nodup Hd hU) mm hmm mm.id rfl]
    rfl

/-- **P3: the first generation from the start's share** (design §4.3, row "start → gen 1"): at the class's lease
mode `.none`, member `i`'s share of the start (`memberShareD`), its machine's file start resources
(`fsStartResG` of a machine with `ServerStart`'s files: the data directory and the WAL area empty) and the empty
package state give the first generation's `memberPcD`: `memberGen`'s first case (`memberFirst`: the slice, and
the WAL area fresh from `walAreasFresh_boot`, `etcdstart/WalAreas.lean:125`) and the address facts.
**Note for P3:** `memberShareD`'s `memberNamesShare` (the lessor's and auth names' slots, which
`NewServer_dist`'s `Hlslot` takes) is dropped here, since `memberFirst` has no row for it: `memberFirst` (or
`memberPcD`) must gain it before P4 can call `NewServer_dist` on a first start, and B4 (a crash inside the
first `NewServer`) must then give it back (see `notes/etcd-dist-restart-axioms.md`, "Design findings"). -/
abbrev memberFirst_of_share.law [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [go_etcd_io.etcd.client.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (m : Member) (σ : state),
    L.goose_go_local_context = lctx → d.members[i]? = some m → ServerStart m σ →
    ⊢ memberShareD c .none d (distPs d) (distCtxs d) boot i -∗
      Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
      ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗
      memberPcD c d boot i L

set_option maxHeartbeats 6400000 in
/-- **P4: member `i`'s machine's crash boot** (proved P4-34; design §4.1-4.3; restated P4-3, 2026-12-02, per
`notes/etcd-crash-t7.md` § "P4-2"): at `EtcdBootC`'s premises, for a deployment of the first class (auth off, lease
mode `.none`, no compaction mode), member `i`'s boot program `serverProg d i` is safe in every generation
(`Net.CrashBootWpGT` at `etcdFsSemStall`'s crash premise `etcdCQ`, the issue record's crash rest, the thread bound
`etcdThreads`, every receipt bound up to `etcdSteps`) from `memberPcD`. The keeps: T10's open and closed backend keeps
`KeepB`, `KeepBc` (binders), the server's keep slot's backend keeps at the member `memberKbOf`/`memberKbcOf`, and the
first generation's keep fixed, `memberKeepFOf` (the slot's `.first` phases), so that nothing here trivializes over a
crash (P4-1's gap 2). Over named hypotheses only:
* `hboot`: P3's boot (`memberGen_boot.law`);
* `hcrash`: the crash law at the keep with the stopped case (P6, `memberGenS_crash_law_holds` at `etcdCQ`);
* `hNSF`, `hNSC`: `NewServer`'s gated law `NewServer.arm.law` at the slot, its `fresh` and `crashed` cases (hNS H1; until
  then `hNS`, every case; until M3 the crash-aware `NewServer` law `NewServer.crashAware_dist.law`, CS-8; discharged by the crash-aware
  canonical proof (A)) at the member's slot keeps;
* `hServe`: the canonical dist `Serve` at auth off, `.none`, no workload (`Serve_dist.specCanonOffNone`, `specCanon`'s instance; the lessor name a binder: lessor option (3), at a
  fresh `γl` from `lease.lessorSlot_alloc`);
* `hCrashC` (P4-33): `bootstrap`'s crash contract at a restart, `bootstrap.specCrashContract` (until M-1 the interim law `bootstrapCrashContract.law`)
  (C-I2), which S5 proved (`bootstrap`'s proof over the restart branch).
No stop law (route (c): the member never stops; `holdForever`). (P4-16) Proved: the generation slot
`memberGenSlot` (allocated with `memberGen` before the run, its token `γh` to the crash handler) and the crash
handler (`memberKeepS_of_genSlot`, then `hcrash` at `atCtx L'`). (P4-17) Proved: the run up to `MainLogger`'s call (registration rights, package initialization, the deployment's literal, `MainDeployment.wp_runR` → `MainDeploymentLogger.wp_runR`); the `sorry` is that call, `hML`: `MainLogger(cv, lg)` from the generation's address facts, the cluster's facts and the generation slot. The plan: the boot allocates the slot `srvKeepInv`
(at `.first false false false` from the fresh areas and raft's initial state, or `.restart false` from the image),
runs `NewServer` by `hNSF`/`hNSC`, `Start` at `K = true` (`isServerBuiltC_of_gapK`), `Serve` by `hServe`, `holdForever`;
the slot's crash token `token γt` (`srvKeepInv_alloc`) goes to the crash handler, which opens the slot with it and
closes it on its crashed side (`memberKeepS_of_srvKeepInv`: its own `£ 1` strips the later, the slot's `£ 2` pays
`memberKeepS` and `hcrash`), then `hcrash`. The other callees by their
proved specs (`server.member_boot_dist`'s). -/
theorem member_crash_boot [HasExt reflectExt] [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d) (env : GoString → GoString)
    (HEnv : env go!"ETCD_VERIFY" = go!"") (Hbl : env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (c : ClusterNames) (i : Nat) (m : Member) (hm : d.members[i]? = some m)
    (Hcok : memberClOk (memberClD c d boot))
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (KeepB KeepBc : GooseLocalGS etcdDistGF → SrvKN etcdDistGF → IProp etcdDistGF)
    (hboot : ∀ L : GooseLocalGS etcdDistGF, memberGen_boot.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
      (memberClD c d boot) (memberCfgD d i) (memberIdD d i))
    (hcrash : memberGen_crash.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
      (memberCrash.memberKeepS (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
        (memberCrash.memberKeepFOf (memberClD c d boot) (memberCfgD d i) (memberIdD d i) KeepB KeepBc)
        KeepB KeepBc)
      etcdCQ)
    -- (one-spec M3, 2026-12-06) `NewServer`'s one triple at the generation's keep slot (`NewServer.arm.law` at the
    -- custody `.gen … L …` tied to the instance's `L`); until then `NewServer.crashAware_dist.law`; (hNS H1,
    -- 2026-12-07) its `fresh` and `crashed` cases (`(gen, stopped)` is proved, `NewServer.arm_law_gen_stopped`)
    (hNSF : ∀ (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF) (ctxs : List (List w8)),
      NewServer.arm.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
        (.fresh ctxs))
    -- (#99 boot8, 2026-12-19) the crashed case with `MainLogger`'s `wal.Exist` before it (`NewServer.armE.law`: a
    -- crash image holds no share of the WAL area, so the Exist step is folded into the arm)
    (hNSC : ∀ (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF) (w : DirImage),
      NewServer.armE.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
        (.crashed w))
    (hServe : ∀ L : GooseLocalGS etcdDistGF, Serve_dist.specCanonOffNone (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (wp_MarshalBoot : ∀ L : GooseLocalGS etcdDistGF,
      proto.MarshalBootConfChange.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    -- (hNS H3, 2026-12-07) `bootstrap`'s first-start crash-mode contract at the dist shape, for the first start's
    -- `bootstrapContractK` (`bootPremiseDistK_of_firstK`): the open law `bootstrap.firstK.law` (H7 proves it); until H3
    -- (P4-25) `bootstrap`'s dist spec `bootstrap.specDist`, which the linking module passed as `bootstrap.wp_proof_dist`,
    -- for the plain `bootstrapContract`
    (hBK : ∀ L : GooseLocalGS etcdDistGF, ∀ [MemStorReg etcdDistGF],
      _root_.Perennial.EtcdGrove.bootstrap.firstK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    -- (P4-33, decided by etcd-grove-03) `bootstrap`'s crash contract, for the restart's `#HbootC`
    -- (`NewServer.specArmC_distK`'s precondition): `bootstrap.specCrashContract` (S5: proved, the server Link's
    -- `wp_bootstrapCrashContract`, which the linking module passes; until M-1 the interim law `bootstrapCrashContract.law`)
    (hCrashC : ∀ L : GooseLocalGS etcdDistGF, ∀ [MemStorReg etcdDistGF],
      bootstrap.specCrashContract (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    -- (P4-25) the cluster's bootstrap log and conf-change rule (the start's `ClusterOk`, as `memberShareD`'s), which
    -- `bootstrapContract` and `NewServer`'s first arm take; `memberClOk` does not carry them
    (Hγb : c.γ.boot = LogEntry.toEntries boot 0 ∧ c.γ.rule = srvRule (W64 0) c.γ.boot)
    -- (#99 boot8, 2026-12-19; as `member_boot_dist`) the #99 premises, bundled (`CorruptLaws.lean`): a hypothesis on
    -- the #99 branches until `corruptLinks_law_holds` discharges it (the landing gate)
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) :
    letI := etcdNetExtsCrashInterpD4b
    Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps (serverProg d i)
      env (memberPcD (GF := etcdDistGF) c d boot i) := by
  intro L hL hE h1 h2 h3
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩
  -- (env80, lean's pin) `ETCD_VERIFY` off in this generation's process, from its environment `env`
  have HEnvOff : EtcdVerifyOff (GF := etcdDistGF) := etcdVerifyOff_of_env ((congrFun hE _).trans HEnv)
  iintro HP Htok
  iunfold memberPcD at HP
  icases HP with ⟨Hpc, #Hdf⟩
  iunfold memberPc at Hpc
  icases Hpc with ⟨Hg, Hgs⟩
  -- the cluster's facts copied out of `memberGen` (persistent), for the crash handler
  iunfold memberGen at Hg
  icases Hg with ⟨#Hcf, Hg⟩
  -- the generation slot (P4-16), its token to the crash handler
  imod token_alloc (GF := etcdDistGF) with ⟨%γh, Htkh⟩
  -- (P4-19) the run's token, which the booted arm holds, so that the run's opening excludes that arm
  imod token_alloc (GF := etcdDistGF) with ⟨%γb, Htkb⟩
  imod inv_alloc memberCrash.memberGenN ⊤ (iprop(memberGen (memberClD c d boot) (memberCfgD d i) (memberIdD d i) ∨
    (£ 1 ∗ token (GF := etcdDistGF) γb ∗ ∃ (r γd : GName) (Sr : RaftState) (kr : SrvKeepKey etcdDistGF) (γph γt : GName),
      ⌜memberCrash.memberKrOk (memberClD c d boot).γk kr⌝ ∗
      memberCrash.memberSlotIds (memberClD c d boot) (memberIdD d i) γd ⟨fl, lctx, nh, gs, th, cr⟩ ∗
      srvKeepInv (lctx := lctx) { (memberClD c d boot).γ with reg := r } (memberIdD d i) (memberCfgD d i).DataDir' γd Sr
        (memberCrash.memberKbOf (memberIdD d i) KeepB ⟨fl, lctx, nh, gs, th, cr⟩)
        (memberCrash.memberKbcOf (memberIdD d i) KeepBc ⟨fl, lctx, nh, gs, th, cr⟩) kr γph γt
        ⟨fl, lctx, nh, gs, th, cr⟩ ∗ token (GF := etcdDistGF) γt) ∨
    (crashed (hC := cr) ∗ token (GF := etcdDistGF) γh))) $$ [Hg] with #Hslot
  · inext; ileft; iunfold memberGen; iframe Hcf Hg
  imodintro
  isplitl [Htok Hgs Htkb]
  · -- the run (P4-16: the remaining goal): the generation slot holds `memberGen`; the boot opens it at the step
    -- that runs `hboot` and allocates the keep slot, and closes it at the booted arm (`notes/etcd-crash-t7.md`
    -- § "P4-12"'s plan, § "P4-15" (b))
    -- (P4-17) the package's registration rights, its initialization, the deployment's literal, then
    -- `MainDeployment.wp_runR` → `MainDeploymentLogger.wp_runR`, then `MainLogger`'s call `hML`
    imod (prometheus.regKeys_alloc (GF := etcdDistGF) server.regQs server_regQsOk) with ⟨%γreg, Hregs⟩
    letI : prometheus.PromRegGS etcdDistGF := ⟨γreg⟩
    ihave Hns := prometheus.idToks_regsFree (GF := etcdDistGF) server.regQs $$ Hregs
    ihave Hown := ownInitializing_of_empty (server.getIsPkgInit (GF := etcdDistGF)) $$ Hgs
    unfold serverProg
    wp_apply (server.wp_initialize' Hfips ((congrFun hE _).trans Hbl) _ server.getIsPkgInit_wf) $$ [Hown Hns] as ⟨-, #Hpkg⟩
    · iframe
    wp_bind (deploymentLit d)
    -- (P4-21, B4R-10) the literal's six later credits, for the generation slot's opening at `NewServer`
    iapply wp_deploymentLit_lc
    iintro %v #Hrepr Hlc4
    -- what `MainLogger`'s run takes of the generation: its address facts, the cluster's facts, the generation slot
    let Rg : IProp etcdDistGF := iprop(memberDistFacts (GF := etcdDistGF) c d boot i ∗
      memberCrash.memberClusterFacts (GF := etcdDistGF) (memberClD c d boot) ∗
      memberCrash.memberGenSlot (memberClD c d boot) (memberCfgD d i) (memberIdD d i) KeepB KeepBc γh γb
        ⟨fl, lctx, nh, gs, th, cr⟩ ∗ token (GF := etcdDistGF) γb ∗ £ 6)
    -- P4's remaining goal (P4-17): `MainLogger(cv, lg)` at a well-formed deployment from `Rg` (P4-12's plan:
    -- `MainLogger.wp_runC true γl` at a fresh `γl`, the `NewServer` step `nsStepC` through the generation slot)
    have hML : ∀ (lg : Loc) (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config), d.WellFormed →
        {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
            zapLoggerOk lg ∗ threadTok ∗ configRepr cv d i ∗ Rg }}
          (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLogger)) (Val #cv))
            (Val #lg))
        {{ RET #(); True }} := by
      intro lg cv Hwf
      haveI : ReceiptBoundLe etcdDistGF (2 ^ 48) := ⟨by unfold etcdSteps at h2; omega⟩
      haveI : ThreadBoundLe etcdDistGF (2 ^ 28) := ⟨by rw [h3]; unfold etcdThreads; omega⟩
      have Hrb48 : receiptBound etcdDistGF ≤ 2 ^ 48 := ReceiptBoundLe.receiptBound_le
      have HLv : srvLevels (GF := etcdDistGF) := by
        unfold srvLevels; rw [h3]; unfold etcdThreads srvLevelK srvRevokeK; omega
      obtain ⟨Hidnd, -⟩ := Hwf.idsNodup
      have hidm' : memberIdD d i = memberId (go!"http://" ++ m.peer) d.token := ids_getD d i m hm
      have Hdir : go!"http://" ++ m.peer ∈ dirD d (memberIdD d i) := by
        rw [hidm', dirD_self d Hidnd i m hm]; simp
      -- the cluster's lease mode `.none` (`memberClOk`): the serve step's lessor tie is vacuous
      have Hlm : (c.view false).kv.lm = .none := Hcok.2.2.2.2.2.2.2.2.1
      wp_start_folded as ⟨#Hzlg, Htok, #Hcfg, HRg⟩
      iunfold Rg at HRg
      icases HRg with ⟨#Hdf, #Hcf', Hslot', Htkb, Hlc4⟩
      -- (FIT (A) step 2) the cluster's workload pin, out of its facts
      ihave #HpinV : kvWlIs (GF := etcdDistGF) (c.view false).kv none $$ []
      · rw [show (c.view false).kv = (memberClD c d boot).γk from rfl, ← kvWlIsM_false]
        iunfold memberCrash.memberClusterFacts at Hcf'
        iapply (etcdstart.clusterFacts_pin (memberClD c d boot).γ (memberClD c d boot).γk
          (memberClD c d boot).issued (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs
          (memberClD c d boot).gen false)
        iexact Hcf'
      iunfold memberDistFacts at Hdf
      icases Hdf with ⟨#Hpaf, #Hat, #Hnbg⟩
      -- (#84 S4) the member's network names (`memberNet` at the cluster's stream registry `c.net`; `srvNet` reads no
      -- registry name) and its own peer address's protocol, from the start's peer facts
      obtain ⟨γn, hγn⟩ : ∃ γn : NetNames etcdDistGF, γn = memberNet (hG := hG) c.net (dirD d) c.γ c.γk := ⟨_, rfl⟩
      have Hγndir : γn.dir = dirD d := by rw [hγn]; rfl
      have HγnN0 : γn.N = srvNet c.γ := by rw [hγn]; rfl
      ihave #Hown : http.httpProtoAtG (Gg := hG.goose_globalGS) m.peer (raftProto (netRh γn)) $$ []
      · rw [hγn]
        iapply (peerFactAt c.net c.γ c.γk d (memberIdD d i) m.peer Hdir)
        iexact Hpaf
      -- the `Serve` step from `Serve_dist.specCanonOffNone` (`specCanon`'s instance) at `K = true` and every lessor name `γl` (P4-33: the
      -- `NewServer` step chooses it: fresh at a first start, the recovered lessor's at a restart)
      have hServeC : ∀ γl : GName, True → server.MainLogger.serveStepC (GF := etcdDistGF) (hG := hG) true γl lg m
          (memberIdD d i) .none (c.view false) := by
        intro γl _ s ρ' E₀' γn' Hcg'
        wp_start_folded as ⟨#Hz, Hup, #Hpin, #Ha⟩
        wp_apply ((hServe ⟨fl, lctx, nh, gs, th, cr⟩) s m.client ρ' E₀' lg γn' (memberIdD d i) (c.view false) γl
            true rfl Hlm Henv.leasePeers) $$ [Hup] as %serr -
        · isplitr
          · iexact Hz
          isplitr
          · ipureintro; exact ⟨inferInstance, Henv.underQuota, Henv.repliesFit, HLv, Hcg'⟩
          isplitl [Hup]
          · rw [Hlm]
            iexact Hup
          isplitr
          · iapply kvWlIsM_none; iexact Hpin
          rw [← etcdAddrAt_eq_W]; iexact Ha
        iapply HΦ; itrivial
      -- P4's remaining goal (P4-18): the `NewServer` step at `K = true`, `γl`, from the lessor half and slot and
      -- the generation slot (P4-15 (b): open the slot, `hboot`, the keep slot by arm, `hNSF`/`hNSC`, close at booted)
      ihave HNS : server.MainLogger.nsStepC (GF := etcdDistGF) (hG := hG) true (fun _ => True) cv lg
          (d.members.map peerOf) γn (memberIdD d i) .none (c.view false)
          (fun ρ => kvCongr ρ.rd.kv (c.view false).kv ∧ v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd) $$ [Hslot' Htkb Hlc4]
      · -- (P4-21) P4-15 (b): at `NewServer`'s step, with `notCrashed`, open the generation slot; the booted arm is
        -- excluded by the run's token `γb`, the crashed arm by `notCrashed`; the unbooted arm's later stripped by
        -- a credit, then P3's boot `hboot` at `⊤ \ memberGenN`
        iunfold server.MainLogger.nsStepC
        iintro %cfg %cluster %M %pu %cu %fgp %bch %Φe Hpre HΦe
        iapply (wp_notCrashed_acc _ _ rfl)
        iintro Hnc
        ihave #Hpp : isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto $$ []
        · iPkgInit
        ihave #Hmarsh : bootMarshal (GF := etcdDistGF) (memberClD c d boot).ps (memberClD c d boot).ctxs
            (memberClD c d boot).bl $$ []
        · unfold memberClD memberClOf
          iapply (bootMarshal_of_spec (wp_MarshalBoot ⟨fl, lctx, nh, gs, th, cr⟩) _ _ _ Hbf.wire) $$ Hpp
        iunfold memberCrash.memberGenSlot at Hslot'
        iinv Hslot' with Hs Hclose
        icases Hs with (Hg | ⟨-, Htkb2, -⟩ | ⟨Hcr, -⟩)
        · icases (lc_split (n := 5) (m := 1)).1 $$ Hlc4 with ⟨Hlc3, Hl1⟩
          imod lc_fupd_elim_later (E := ⊤ \ ↑memberCrash.memberGenN) $$ Hl1 Hg with Hg
          imod (hboot ⟨fl, lctx, nh, gs, th, cr⟩ Hcok) $$ Hmarsh Hg with Hb
          -- P4's remaining goal (P4-21): per arm of P3's boot, the keep slot (first start: `srvKeepFirst_alloc`
          -- from `memberBoot`'s raft state, vacancy and snapshot map and `wal.bootResLeftD`; restart:
          -- `srvCrashImage_splitK` then `srvKeepRestart_alloc` at the key `srvKeyR ρo γm D`, `srvKeyR_at`), the
          -- slot closed at its booted arm (`£ 1 ∗ token γb`), then `hNSF`/`hNSC` at the arm and `isServerBuiltC_of_gapK`
          icases Hb with (⟨%ρ, %E₀, %Φs, %r, %Hkc, Hmb, Hwb⟩ | Hb)
          · -- (P4-22, P4-24) a first start: the keep slot at `.first false false false`, the key `srvKeyF ρ γ γc γi a True`
            iunfold etcdstart.memberBoot at Hmb
            icases Hmb with ⟨%Hρb, %Hnsn, Hsp, ⟨Hnb, Hrs, Hv⟩, #Hsrl, #Hidc, #Hpfxi, #Hidk, #HNZ0, #Hpmint, #Hrdctx,
              Hids, Hwtok, Hidx, Hcokm, Hrev, Hnk, Hlw, #Hkvinv, Hreg, %γd, %Hsloc, Hsdir⟩
            icases (lc_split (n := 2) (m := 3)).1 $$ Hlc3 with ⟨Hlc2, Hlr⟩
            icases (lc_split (n := 2) (m := 1)).1 $$ Hlr with ⟨-, Hl1⟩
            -- (hNS H3, 2026-12-07) T3's one-shots, pending, their names the key's (`srvKeyF ρ γ γc γi a sd`)
            imod (dghostVar_alloc (GF := etcdDistGF) (none : Option SrvOpenKeyT)) with ⟨%γc, Hγc⟩
            imod (dghostVar_alloc (GF := etcdDistGF) false) with ⟨%γi, Hγi⟩
            -- (hNS H7, N4 T4 rev. 2, 2026-12-08) the backend open's crashed-side token, its name the key's
            imod (token_alloc (GF := etcdDistGF)) with ⟨%γo, Hγo⟩
            imod (token_alloc (GF := etcdDistGF)) with ⟨%γoq, Hγoq⟩
            -- (hNS H7, (d)+F1 amendment (u), 2026-12-09) the backend file's one-shot, pending, its name the key's
            imod (dghostVar_alloc (GF := etcdDistGF) (none : Option Fs.Ino)) with ⟨%γbk, Hγbk⟩
            -- (T4 rev. 3, G-F2, #84 7547214090) split: one half to the slot's row (`srvKeepFirst_alloc`), one to code
            -- (`srvMemberDir`)
            icases dghostVar_split γbk (none : Option Fs.Ino) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)
              $$ [Hγbk] with ⟨Hγbk, Hγbkr⟩
            · rw [DFrac.op_own, Qp.half_add_half]; iexact Hγbk
            imod (srvKeepFirst_alloc (memberCfgD d i) { (memberClD c d boot).γ with reg := r } (memberIdD d i) γd
              (memberCrash.memberKbOf (memberIdD d i) KeepB ⟨fl, lctx, nh, gs, th, cr⟩)
              (memberCrash.memberKbcOf (memberIdD d i) KeepBc ⟨fl, lctx, nh, gs, th, cr⟩)
              (fun a x γw γdr => srvKeyF ρ { (memberClD c d boot).γ with reg := r } γc γi γo γoq a (fun _ => iprop(True)) x γw γbk γd γdr)
              γc γo γoq γbk (fun _ _ _ _ _ _ hk => ⟨hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.1, hk.2.2.1, hk.2.2.2.2.1,
                hk.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.1, ⟨r, hk.2.1⟩, hk.2.2.2.2.2.2.2.2.2.2.1,
                hk.2.2.2.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2.2.2⟩)
              Hsloc (⊤ \ ↑memberCrash.memberGenN) walN_sub_bootMask)
              $$ [Hlc2 Hnc Hwb Hrs Hv Hsdir Hγbkr]
              with ⟨Hnc, %x, %γph, %γt, %a, %γw, %γdr, Hwbk, Hva, #Hkinv, Hph, Htkt, Hcw, Hcdr⟩
            · iframe
            -- (B4 S8) the member's facts for the generation slot's booted arm (`memberSlotIds`)
            imod (idKeyFact_pfxOk _ _ _ _ _ _ _ _ (⊤ \ ↑memberCrash.memberGenN) idClusterN_sub_bootMask)
              $$ Hidc Hidk with %Hpok
            ihave #Hsids : memberCrash.memberSlotIds (memberClD c d boot) (memberIdD d i) γd
                ⟨fl, lctx, nh, gs, th, cr⟩ $$ []
            · iunfold memberCrash.memberSlotIds
              isplitr
              · ipureintro
                refine ⟨Hsloc, ?_⟩
                rw [← Hρb.2.2.2.2.1]; exact Hpok
              isplitr
              · rw [show (memberClD c d boot).gen = ρ.ids.gen from (Hkc.2.trans Hcok.2.2.2.1).symm,
                  ← Hρb.2.2.2.2.1]
                iexact Hpfxi
              iExactEq Hnbg; rfl
            imod Hclose $$ [Hl1 Htkb Htkt] with -
            · inext; iright; ileft
              iframe Hl1 Htkb
              iexists r, γd, RaftState.init, srvKeyF ρ { (memberClD c d boot).γ with reg := r } γc γi γo γoq a
                (fun _ => iprop(True)) x γw γbk γd γdr, γph, γt
              iframe Hkinv Htkt Hsids
              ipureintro; exact memberCrash.memberKrOk_keyF _ γc γi γo γoq a _ x γw γbk γd γdr Hkc
            imodintro
            iframe Hnc
            -- a fresh lessor name and its slot (lessor option (3); P4-33: in the first start's arm only)
            imod (lessorSlot_allocH (hG := hG)) with ⟨%γl, -, Hlh, Hls⟩
            -- (P4-25) `bootstrap`'s contract at the member's registry `r` (`bootPremiseDist`, as `MainLogger.wp_proof`)
            -- (P4-31) `bootstrap`'s spec at the ambient instance `hG` (not `atCtx ⟨fl, lctx, …⟩`)
            have wpBD : ∀ [MemStorReg etcdDistGF],
                _root_.Perennial.EtcdGrove.bootstrap.firstK.law (GF := etcdDistGF) (hG := hG) :=
              hBK ⟨fl, lctx, nh, gs, th, cr⟩
            letI : MemStorReg etcdDistGF := ⟨r⟩
            haveI : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by rw [h3]; unfold etcdThreads; omega⟩
            haveI : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at h2; omega⟩
            obtain ⟨Hidr, HU⟩ := (BootGoD.of_wf Hd).go (gmOf m) (memberIdD d i)
              (by rw [hidm']; exact gms_zip_mem d i m hm)
            ihave #Pesrv : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
            · iPkgInit
            ihave #Hbp := bootPremiseDistK_of_firstK wpBD (2 ^ 48 - 1)
                (distPs d) (LogEntry.toEntries boot 0) (distCtxs d) (dirD d) d.token (gmOf m).Name'
                (urlsN (gmsD d) (gmOf m)) (memberIdD d i) ⟨inferInstance, inferInstance, inferInstance⟩
                ⟨fl, lctx, nh, gs, th, cr⟩ γph γt (srvKeyF ρ { (memberClD c d boot).γ with reg := r } γc γi γo γoq a (fun _ => iprop(True)) x γw γbk γd γdr)
                (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc)
                Hfips Hidr HU ⟨boot, Hbf.boot, rfl⟩ $$ Pesrv
            -- (P4-26) the configuration: member `i`'s, auth off (as `MainLogger.wp_proof`)
            iunfold configRepr at Hcfg
            icases Hcfg with ⟨%m', %Hm', -⟩
            obtain ⟨Hm'', Hcv⟩ := Hm'
            obtain rfl : m = m' := Option.some.inj (hm.symm.trans Hm'')
            generalize hcl : cv.Cluster' = cl at Hcv
            subst Hcv
            icases Hpre with ⟨%Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfgc, #Hflc, #Hnp, Htok⟩
            -- (#84 S4) the member's network's HTTP side, from the start's peer facts
            have Hγn0 : γn.N = srvNet ({ (memberClD c d boot).γ with reg := r } : SrvRaft) ∧ γn.dir = dirD d :=
              ⟨by rw [hγn]; rfl, Hγndir⟩
            ihave #Hnet : netHttpOk γn (memberIdD d i) $$ []
            · rw [hγn]
              iapply netHttpOk_of_facts c.net c.γ c.γk d (memberIdD d i) (dirD_ok Hd).1
              isplitr
              · iexact Hpaf
              iexact Hnp
            obtain ⟨Hcfgeq, Hfgp, Hdom, Hct⟩ := Hsc
            rw [memberCfg_off (configOf d m cl) lg cluster pu cu _ Hcls.1] at Hcfgeq
            have hdd : cfg.DataDir' = (memberCfgD d i).DataDir' := by
              rw [Hcfgeq]; simp only [memberCfgD, memberDirCfg, members_getD d i m hm]; rfl
            have hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' := by
              rw [Hcfgeq]; unfold memberCfg; exact srvWalDirOf_lit _
            subst Hcfgeq
            -- the deployment's pure facts (`MainLogger.lean:107-142`)
            have Hbgo := BootGoD.of_wf Hd
            obtain ⟨-, -, Hnok, Hmlen, Hnlen⟩ := Hd.members
            simp only [typed.maxMembers] at Hmlen
            have HnL : m.name.length ≤ 200 := by
              have h := Hnlen m (List.mem_of_getElem? hm); unfold typed.maxNameLen at h; exact h
            have Hdok : netDirOk (dirD d) := dirD_ok Hd
            have Hmm : m ∈ d.members := List.mem_of_getElem? hm
            have Hpf : addrFits m.peer := by
              refine etcd_dist.addrOk_addrFits (Hd.addrs.2 m.peer ?_)
              unfold Deployment.addrs
              exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, Hmm, by simp⟩)
            have Hcfit : addrFits m.client := by
              refine etcd_dist.addrOk_addrFits (Hd.addrs.2 m.client ?_)
              unfold Deployment.addrs
              exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, Hmm, by simp⟩)
            have Hbc : rafthttp.bootCfg (dirD d) (distPs d) := rafthttp.bootCfg_of_le _ (distPs d)
              (fun f => by rw [dirD_ne_nil Hd, Hbgo.perm.mem_iff])
              (by rw [Hbgo.perm.length_eq, ids_length]; unfold peersMax; exact Nat.le_trans Hmlen (by decide))
            have hblen : boot.length = d.ids.length := by rw [Hbf.boot.1, Hbgo.perm.length_eq]
            have Hbl : (LogEntry.toEntries boot 0).length ≤ 2 ^ 60 := by
              simp [LogEntry.toEntries, hblen, ids_length]; omega
            have Hret : d.cfg.retention = W64 0 := by
              have h := Hcls.2.2
              word
            have Htb : threadBound etcdDistGF ≤ 2 ^ 28 := by rw [h3]; unfold etcdThreads; omega
            have HrbN : receiptBound etcdDistGF ≤ (2 ^ 48 - 1) + 1 := by have := Hrb48; omega
            have HwbN : (2 ^ 48 - 1) + 7 + bootWB ≤ backend.wbInit := by unfold bootWB backend.wbInit; omega
            have HU8 : ∀ k, (M.lookup k).isSome → utf8Valid k := by
              intro k hk
              have h := (Hdom k).1 hk
              rw [peerOf_names] at h
              obtain ⟨mm, hmm, rfl⟩ := List.mem_map.1 h
              exact utf8Valid_of_ascii _ (nameOk_ascii _ (Hnok mm hmm))
            have Hurls : urlsN (gmsD d) (gmOf m) ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ :=
              ⟨rfl, rfl, fun n => by rw [Hdom n, peerOf_names, ← gms_names], rfl⟩
            ihave #Hsls' : [∗map] n ↦ sl ∈ M, sl ↦*□ iuOf (gmsD d) n $$ []
            · rw [← iuP_peerOf]; iexact Hsls
            obtain ⟨hraft, hc0', hch', hlog', hpfx, hΦs, hNx, hslg, hrau, hmlt⟩ := Hρb
            ihave #Hpeers : □ ∀ (pid : w64) (a : GoString),
                ⌜pid ∈ ({ (memberClD c d boot).γ with reg := r } : SrvRaft).vs ∧ pid ≠ memberIdD d i ∧
                  go!"http://" ++ a ∈ dirD d pid⌝ -∗
                http.httpProtoAtG (Gg := hG.goose_globalGS) a (raftProto (netRh γn)) $$ []
            · imodintro
              iintro %pid %a %ha
              rw [hγn]
              iapply (peerFactAt c.net c.γ c.γk d pid a ha.2.2)
              iexact Hpaf
            ihave #Hcci : context.isClosedchanInit (GF := etcdDistGF) $$ []
            · iapply context.isClosedchanInit_of_init
              iPkgInit
            -- the WAL's fresh slot and the keep slot at the configuration's data directory
            iunfold wal.bootResLeftKA at Hwbk
            icases Hwbk with ⟨-, Hwa⟩
            rw [← hdd]
            -- `NewServer` by the one triple's case `(gen, fresh)` (`NewServer.arm.law`), at auth off and the names'
            -- compaction mode, the key `srvKeyF ρ`, the frame `R := emp` (one-spec M3, 2026-12-06: until then the
            -- crash-aware law's fresh arm `specArmF_distK`)
            -- (P4-31) the law at the ambient instance `hG` (`atCtx ⟨fl, lctx, …⟩` is it only up to unfolding, which the
            -- precondition's `isPkgInit` against `Pesrv` does not finish)
            have hNSa : NewServer.arm.law (GF := etcdDistGF) (hG := hG)
                (.gen ⟨inferInstance, inferInstance, inferInstance⟩ ⟨fl, lctx, nh, gs, th, cr⟩ γph γt (srvKeyF ρ { (memberClD c d boot).γ with reg := r } γc γi γo γoq a (fun _ => iprop(True)) x γw γbk γd γdr)
                  (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
                (.fresh (distCtxs d)) :=
              hNSF ⟨fl, lctx, nh, gs, th, cr⟩ γph γt (srvKeyF ρ { (memberClD c d boot).γ with reg := r } γc γi γo γoq a (fun _ => iprop(True)) x γw γbk γd γdr) (distCtxs d)
            -- (#99 boot8, 2026-12-19) `restart := wal.Exist(cfg.WALDir())` on the data directory the generation's keep slot
            -- holds (`existBefore.dir.law`'s case `(gen, fresh)`, proved: `existBefore.dir_gen_fresh_holds`), then `NewServer`
            rw [hwd]
            wp_apply (existBefore.dir_gen_fresh_holds (GF := etcdDistGF) (hG := hG) (.gen ⟨inferInstance, inferInstance, inferInstance⟩
                ⟨fl, lctx, nh, gs, th, cr⟩ γph γt (srvKeyF ρ { (memberClD c d boot).γ with reg := r } γc γi γo γoq a (fun _ => iprop(True)) x γw γbk γd γdr)
                (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc)) rfl (distCtxs d)
                { (memberClD c d boot).γ with reg := r } ρ (memberIdD d i) _ rfl)
                $$ [Hwa Hva Hph Hnb Hreg Hγc Hγi Hγbk Hγo Hγoq Hcw Hcdr] as %rb Hmd
            · simp only [srvMemberDir]
              iexists γd, γc, γi, γo, γoq, a, (fun _ => iprop(True)), x, γw, γbk, γdr
              isplitr
              · ipureintro; exact ⟨rfl, Hsloc⟩
              isplitl [Hγc]
              · iexact Hγc
              isplitl [Hγi]
              · iexact Hγi
              isplitl [Hγbk]
              · iexact Hγbk
              isplitl [Hγo]
              · iexact Hγo
              isplitl [Hγoq]
              · iexact Hγoq
              isplitl [Hcw]
              · iexact Hcw
              isplitl [Hcdr]
              · iexact Hcdr
              isplitl [Hwa]
              · iExactEq Hwa; rfl
              isplitl [Hva]
              · iexact Hva
              isplitr
              · iExactEq Hkinv; rfl
              isplitl [Hph]
              · iexact Hph
              isplitl [Hnb]
              · iExactEq Hnb; rfl
              iunfold memStorRegAuth; iExactEq Hreg; rfl
            iapply HΦe
            iintro %Φ' HΦ'
            (try wp_auto)
            -- (P4-29) back to the hypotheses' form of the configuration (`wp_auto` reduced `configOf`'s fields):
            -- at the reduced form, `wp_apply`'s unification with the spec runs out of memory
            rw [show memberCfg
                  { Name' := m.name, Peer' := m.peer, Client' := m.client, Health' := m.health, Cluster' := cl, Token' := d.token,
                    CompactorMode' := d.cfg.compactorMode, Retention' := d.cfg.retention, SnapCount' := d.cfg.snapCount,
                    CatchUp' := d.cfg.catchUp, Auth' := false, CorruptCheckTime' := d.cfg.corruptCheckTime,
                    CompactHashCheckTime' := d.cfg.compactHashCheckTime, InitialCorruptCheck' := d.cfg.initialCorruptCheck, BlockingDefrag' := m.blockingDefrag } lg cluster pu cu
                  (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp) =
                memberCfg
                  { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
                    Client' := (configOf d m cl).Client', Health' := (configOf d m cl).Health', Cluster' := (configOf d m cl).Cluster',
                    Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
                    Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
                    CatchUp' := (configOf d m cl).CatchUp', Auth' := false,
                    CorruptCheckTime' := (configOf d m cl).CorruptCheckTime',
                    CompactHashCheckTime' := (configOf d m cl).CompactHashCheckTime',
                    InitialCorruptCheck' := (configOf d m cl).InitialCorruptCheck', BlockingDefrag' := (configOf d m cl).BlockingDefrag' } lg cluster pu cu
                  (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp) from rfl]
            -- (no-mode N3 m5a) this generation's fresh auth names (every server is built at `.on γa`)
            imod (auth.namesFresh_alloc (GF := etcdDistGF)) with ⟨%γa, Hγa⟩
            have wpNS2 := hNSa (memberCfg
                  { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
                    Client' := (configOf d m cl).Client', Health' := (configOf d m cl).Health', Cluster' := (configOf d m cl).Cluster',
                    Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
                    Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
                    CatchUp' := (configOf d m cl).CatchUp', Auth' := false,
                    CorruptCheckTime' := (configOf d m cl).CorruptCheckTime',
                    CompactHashCheckTime' := (configOf d m cl).CompactHashCheckTime',
                    InitialCorruptCheck' := (configOf d m cl).InitialCorruptCheck', BlockingDefrag' := (configOf d m cl).BlockingDefrag' } lg cluster pu cu
                  (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp)) ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩
                { (memberClD c d boot).γ with reg := r } (memberIdD d i) ρ E₀ (2 ^ 48 - 1)
                γn (dirD d) .none γl γa iprop(emp) trivial
            -- (P4-30) the configuration an atom, so that `wp_apply`'s unification does not unfold its value
            generalize hcfgv : memberCfg
                    { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
                      Client' := (configOf d m cl).Client', Health' := (configOf d m cl).Health', Cluster' := (configOf d m cl).Cluster',
                      Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
                      Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
                      CatchUp' := (configOf d m cl).CatchUp', Auth' := false,
                      CorruptCheckTime' := (configOf d m cl).CorruptCheckTime',
                      CompactHashCheckTime' := (configOf d m cl).CompactHashCheckTime',
                      InitialCorruptCheck' := (configOf d m cl).InitialCorruptCheck', BlockingDefrag' := (configOf d m cl).BlockingDefrag' } lg cluster pu cu
                    (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp) = cfgv at wpNS2 ⊢
            iapply wpNS2 $$ [Htok Hids Hwtok Hidx Hcokm Hrev Hnk Hlw Hmd Hlh Hls Hγa]
            · iunfold bootPremiseDistK at Hbp
              subst hcfgv
              -- (P4-30) framed one by one (a bare `iframe` on this context does not finish); the bundles by their
              -- introduction laws
              isplitr
              · iapply (MemberDir.envOk_intro HEnvOff Htb Hrb48 Henv.underQuota Henv.disk)
                isplitr
                · iexact Pesrv
                iexact Hcci
              isplitr
              · iapply (MemberDir.cfgOk_intro (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
                    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
                  ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ { (memberClD c d boot).γ with reg := r }
                  (memberIdD d i) (dirD d) ρ .none (2 ^ 48 - 1)
                  (bootCfgOk_of _ rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl)
                  ⟨rfl, discoveryZero_len, HU8, dirFits_memberDataDir m.name HnL⟩
                  (show mvcc.batchLimitOk (W64 0) from ⟨by simp, by simp [mvcc.rangeLimitMax]⟩)
                  (show v3rpc.etcdMaxRequestBytesOk (uint.nat (W64 1572864)) by
                    simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
                  v3rpc.maxTxnOpsOk_default (raftNode.bootCfg_of _ rfl) (lease.minTTLCfg_of _ rfl rfl rfl hmlt.1 hmlt.2) (storage.openMmapOk_of_quota_zero _ rfl rfl)
                  rfl hwd (fun h => absurd h Hnsn) ⟨fgp, Hfgp, rfl⟩
                  (v3compactor.bootCfg_off _ _ _ Hret)
                  (memberCfg_tokenOk _ _ _ _ _ _)
                  (lease.bootCfg_of_run hslg)
                  hraft Hγb.2 (by show c.γ.boot.length ≤ 2 ^ 60; rw [Hγb.1]; exact Hbl)
                  (peerURLsDir_httpURL _ (memberIdD d i) m.peer Hdok Hdir)
                  (etcdURLsFit_httpURL m.peer Hpf) (etcdURLsFit_httpURL m.client Hcfit) HrbN HwbN)
                isplitr
                · iExactEq Hfg; rfl
                isplitr
                · iExactEq Hflc; rfl
                isplitr
                · iExactEq Hzlg; rfl
                iunfold bootCfgRO
                isplitr
                · iExactEq Hpu; rfl
                isplitr
                · iExactEq Hcu; rfl
                isplitr
                · iExactEq Hclm; rfl
                isplitr
                · iExactEq Hsls'; rfl
                ipureintro; exact fun _ => etcd_dist.advOk_iuOf (by assumption) m (by first | assumption | exact List.mem_of_getElem? (by assumption))
              isplitr
              · simp only [MemberDir.bootContract]
                iapply Hbp
                · ipureintro
                  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Hurls, Hcok.2.2.2.2.2.2.2.1,
                    (by show c.γ.rule = _; rw [Hγb.2, Hγb.1]), Hγb.1⟩
                · iunfold bootRTOk
                  iexists γn
                  isplitr
                  · iexact Hpeers
                  · iexact Hnp
              isplitl [Htok]
              · iexact Htok
              -- the data directory held by the generation's keep slot (`srvMemberDir (gen …) (fresh _)`)
              isplitl [Hmd]
              · iExactEq Hmd; rfl
              isplitr
              · iexact Hsrl
              isplitl [Hids Hwtok]
              · iapply (srvReqIds_intro_nr ρ E₀ (memberIdD d i) hpfx (Hcok.lm_ne Hkc))
                isplitr
                · iexact Hidc
                isplitr
                · iexact Hpfxi
                isplitr
                · iexact Hidk
                isplitr
                · iexact HNZ0
                isplitl [Hids]
                · iexact Hids
                isplitl [Hwtok]
                · iexact Hwtok
                isplitr
                · iexact Hpmint
                iexact Hrdctx
              isplitl [Hidx Hcokm Hrev Hnk Hlw]
              · iapply (MemberDir.kvMember_intro ρ E₀ hc0' hch' hlog' hNx)
                isplitr
                · (try simp only [kvInvM_false])
                  iexact Hkvinv
                isplitl [Hidx]
                · iexact Hidx
                isplitl [Hcokm]
                · iexact Hcokm
                isplitl [Hrev]
                · iexact Hrev
                isplitl [Hnk]
                · iexact Hnk
                iexact Hlw
              isplitl [Hlh Hls]
              · iapply (lease.lessorFresh_intro γl)
                isplitl [Hlh]
                · iexact Hlh
                iexact Hls
              isplitl [Hγa]
              · iexact Hγa
              isplitr
              · iapply (rafthttp.memberNet_intro γn _ _ (memberIdD d i) (dirD d) Hγn0.1 Hγn0.2 Hdok
                  (by show rafthttp.bootCfg (dirD d) (memberClD c d boot).γ.vs; rw [Hcok.2.2.2.2.2.2.2.1]; exact Hbc))
                isplitr
                · iexact Hnet
                rw [hγn]
                iapply (peerAddrsOk_of_facts c.net c.γ c.γk d)
                isplitr
                · iexact Hpaf
                iexact Hnp
              iempintro
            subst hcfgv
            iintro !> %srv %err Hres
            -- the post: the error arm as is; on success, `isServerBuiltC` from the built part at the start point
            -- (`srvBuiltS`: at a first start `A' = []`, so `startKV _ [] = bootKV`) and the stop's slot
            -- (`srvStop.slot_intro`), into `memberBuiltLK true` (the keep's phase half and row facts dropped)
            icases Hres with ⟨-, (⟨⟨%Hsn, %Herr⟩, Htok, -⟩ | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ,
              %at₀, %A', %D', %k0, %HE, Hbuilt, Hserved, Hnetup, Hlrun, Hkeep, -⟩)⟩
            · iapply HΦ'
              ileft
              isplitr
              · ipureintro; exact Herr
              iexact Htok
            subst Herr
            obtain ⟨HEa, HEam, HEl, HdsS⟩ := HE
            simp only [dsStart] at HdsS
            obtain ⟨rfl, rfl⟩ := HdsS
            iunfold MemberDir.srvServed at Hserved
            icases Hserved with ⟨Hstk, #Hwb, Hserve, Hsv, Hmon, HCR, Hrc, #Hcca, -⟩
            iunfold MemberDir.netUp at Hnetup
            icases Hnetup with ⟨#Hnm, Htokp, HServeR⟩
            iunfold MemberDir.srvLeaseRun at Hlrun
            icases Hlrun with ⟨⟨%recs, %ls, %mt, -, Hli⟩, -⟩
            icases (BI.persistent_entails_left (lease.srvInvAt_peerRt srv E _ _)) $$ Hli with ⟨Hli, #Hprt⟩
            ihave Hlr : srvLeaseRd srv E .none $$ [Hli]
            · iapply (srvLeaseRd_of_srvInvAt srv E true _) $$ Hli
            -- (#99 boot8) the storage facts of `srvCheckFacts`, kept from the built row (`srvBuiltRC_storage`)
            iunfold MemberDir.srvBuiltS at Hbuilt
            icases CorruptionCheck.srvBuiltRC_storage (by rw [hch']; rfl) $$ Hbuilt with ⟨Hbuilt, #Hst⟩
            icases Hst with ⟨#Hai, #Hsi⟩
            ihave Hsb : isServerBuiltC (.on γa) srv γA ci TM E ρ ρ.rd k0
                (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn (memberIdD d i) (srvTrKey γn γk) (srvTrStopK γk))
                γrn b (W64 0) at₀ (W64 0) bootKVOn (2 ^ 48 - 1) (rnWalTokLM true γrn (srvRAddr srv))
                $$ [Hbuilt Hkeep]
            · iunfold isServerBuiltC
              isplitl [Hbuilt]
              · iExactEq Hbuilt; rfl
              iapply (srvStop.slot_intro srv _ E γrn γk _ rfl) $$ Hkeep
            iunfold srvMonitorCfg at Hmon
            icases Hmon with ⟨#Hmc, #Hmd, #Hmf, Hlgm, #Hmw⟩
            -- (#99 boot8, 2026-12-19) the corruption checks' resources, from the post's raw materials and serving stock
            -- (`srvCorruptRes_initCheck`, as the X04 arm): the running monitors' for the row, and the initial check, which
            -- borrows a store token from the stock and gives it back before the row is built (valid at either `Exist` answer)
            have hmemOf : v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd :=
              ⟨by rw [hraft]; try rfl, Hkc.1.2.1, Hkc.1.2.2.1, Hkc.1.2.2.2.1⟩
            ihave #Hcf : CorruptionCheck.srvCheckFacts srv E (dirD d) ⟨c.γ, [], W64 0⟩ c.γk ρ.rd $$ []
            · -- (#99 boot8) the peers clause: mux's tie and length step, the directory from the start's peer facts
              iapply (CorruptionCheck.srvCheckFacts_of_dir γn
                  (CorruptionCheck.hkvProtoLen_net γn) srv E (dirD d) _ _ ρ.rd
                  (by rw [hγn]; exact etcd_dist.memberNet_htie c.net (dirD d) c.γ c.γk))
              iframe Hcci Hprt Hai Hsi
              isplitr
              · iPkgInit
              iapply (CorruptionCheck.peerDirOk_of_addrs γn (dirD d) Hγndir Hdok)
              rw [hγn]
              iapply (peerAddrsOk_of_facts c.net c.γ c.γk d)
              isplitr
              · iexact Hpaf
              iexact Hnp
            icases CorruptionCheck.srvCorruptRes_initCheck (hCL ⟨fl, lctx, nh, gs, th, cr⟩).1 srv E (dirD d)
                ⟨c.γ, [], W64 0⟩ c.γk ρ.rd hmemOf $$ [HCR Hstk] with ⟨Hcres, Hic⟩
            · iframe Hcf HCR Hstk
            iapply HΦ'
            iright
            isplitr
            · ipureintro; rfl
            isplitl [Htok]
            · iexact Htok
            iexists ρ, E₀, γl
            isplitr
            · ipureintro; exact ⟨⟨Hkc.1, hmemOf⟩, trivial⟩
            iright
            iapply Hic
            iintro Hstk
            ihave HmonR : srvMonitorsRun srv E ρ.rd true $$ [Hcres Hstk]
            · iapply (CorruptionCheck.srvMonitorsRun_of_res srv E ρ.rd
                  (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)) (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) bch
                  rfl rfl (by exact Hct) rfl HLv)
              iframe Hcres Hstk
              isplitr
              · iExactEq Hmc; rfl
              isplitr
              · iExactEq Hmd; rfl
              isplitr
              · iExactEq Hmf; rfl
              isplitr
              · iexact Hfgc
              iExactEq Hmw; rfl
            iunfold memberBuiltLK
            iexists γA, ci, TM, E, γrn, b, memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
                (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp), τ,
              (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn (memberIdD d i) (srvTrKey γn γk) (srvTrStopK γk)), at₀,
              (W64 0), bootKVOn, γa, k0
            isplitr
            · ipureintro; exact ⟨HEa, HEam, hrau, rfl, ⟨rfl, rfl⟩, rfl, HEl, rfl⟩
            isplitr
            · iexact Hwb
            isplitl [Hsb]
            · iexact Hsb
            isplitl [Hserve]
            · iExactEq Hserve; rfl
            isplitl [Hsv]
            · iexact Hsv
            isplitl [HmonR]
            · iexact HmonR
            isplitl [Hlgm]
            · iexact Hlgm
            isplitl [Hrc]
            · iexact Hrc
            isplitr
            · iexact Hnm
            isplitl [Htokp]
            · iexact Htokp
            isplitl [HServeR]
            · simp only [memberPeerServeRes, Bool.false_eq_true, ↓reduceIte]
              iexact HServeR
            isplitl [Hlr]
            · iexact Hlr
            -- (#84 part 2, B) the TLS fallback off: `memberCfg` leaves `ClientCertAuthEnabled` false
            iExactEq Hcca <;> rfl
          · -- P4's remaining goal (P4-24), restart: from `Hb` (`memberRestartBoot γ' ρ E₀ Φs id ∗ srvCrashImage γ' ρo
            -- id (memberCfgD d i).DataDir'`, `γ' = { c.γ with reg := r }`, `restartNames ρo ρ`, `kvCongr`), `Hlc3`,
            -- `Htkb`, `Hnc`, `Hclose`, the lessor half/slot: `srvCrashImage_splitK`, `srvKeepRestart_alloc` at
            -- `srvKeyR ρo γm D`, close `Hclose` at the booted arm, then `hNSC` and `isServerBuiltC_of_gapK`
            -- for `WP NewServer(cfg) {{ Φ' }}`
            -- (P4-33) the image split, the keep slot at `.restart false false` (key `srvKeyR ρo γm D`), the
            -- generation slot closed at its booted arm
            icases Hb with ⟨%ρo, %ρ, %E₀, %Φs, %γ', %Hrn, Hrb, Himg⟩
            obtain ⟨⟨r, rfl⟩, Hrno, Hkc, Hgo⟩ := Hrn
            iunfold srvCrashImage at Himg
            icases Himg with ⟨%S, %σ, %ix, %A, %D, %mb, %Mi, Himg⟩
            imod srvCrashImage_splitK _ ρo (memberIdD d i) _ S σ ix A D mb Mi (⊤ \ ↑memberCrash.memberGenN) $$ Himg
              with ⟨%γm, %γd', %x, %Hsl, Hrest, Hva, Hrs, Hct, Hsk⟩
            icases (lc_split (n := 4) (m := 1)).1 $$ Hlc3 with ⟨Hlc2, Hl1⟩
            imod (srvKeepRestart_alloc { (memberClD c d boot).γ with reg := r } (memberIdD d i)
              (memberCfgD d i).DataDir' γd' S
              (memberCrash.memberKbOf (memberIdD d i) KeepB ⟨fl, lctx, nh, gs, th, cr⟩)
              (memberCrash.memberKbcOf (memberIdD d i) KeepBc ⟨fl, lctx, nh, gs, th, cr⟩)
              (srvKeyR ρo γm D) ρo γm γd' D x (⊤ \ ↑memberCrash.memberGenN) Hsl (srvKeyR_at ρo γm D _))
              $$ [Hlc2 Hrs Hct Hsk] with ⟨%γph, %γt, #Hkinv, Hph, Htkt⟩
            · iframe
            -- (B4 S8) the member's facts for the generation slot's booted arm (`memberSlotIds`), from the restart's
            iunfold memberRestartBoot at Hrb
            icases Hrb with ⟨%Hρb, %Hnsn, #Hsrl, #Hidc, #Hpfxi, #Hidk, #HNZ0, #Hpmint, #Hrdctx, Hids, Hwtok, Hkvs,
              Hcokm, Hrev, Hrd, Hlw, #Hkvinv⟩
            imod (idKeyFact_pfxOk _ _ _ _ _ _ _ _ (⊤ \ ↑memberCrash.memberGenN) idClusterN_sub_bootMask)
              $$ Hidc Hidk with %Hpok
            ihave #Hsids : memberCrash.memberSlotIds (memberClD c d boot) (memberIdD d i) γd'
                ⟨fl, lctx, nh, gs, th, cr⟩ $$ []
            · iunfold memberCrash.memberSlotIds
              isplitr
              · ipureintro
                refine ⟨Hsl, ?_⟩
                rw [← Hρb.2.2.2.2.1]; exact Hpok
              isplitr
              · rw [show (memberClD c d boot).gen = ρ.ids.gen from (Hkc.2.trans Hcok.2.2.2.1).symm,
                  ← Hρb.2.2.2.2.1]
                iexact Hpfxi
              iExactEq Hnbg; rfl
            imod Hclose $$ [Hl1 Htkb Htkt] with -
            · inext; iright; ileft
              iframe Hl1 Htkb
              iexists r, γd', S, srvKeyR ρo γm D, γph, γt
              iframe Hkinv Htkt Hsids
              ipureintro
              exact memberCrash.memberKrOk_keyR γm D ⟨kvCongr_trans Hrno.2.1 Hkc.1, Hgo.trans Hkc.2⟩
            imodintro
            iframe Hnc
            -- a fresh lessor name and its slot (as the first start; one-spec M3: `lease.lessorFresh`)
            imod (lessorSlot_allocH (hG := hG)) with ⟨%γl, -, Hlh, Hls⟩
            -- (P4-33) `bootstrap`'s crash contract at the ambient instance (P4-31's lesson)
            have hCC : ∀ [MemStorReg etcdDistGF], bootstrap.specCrashContract (GF := etcdDistGF) (hG := hG) :=
              hCrashC ⟨fl, lctx, nh, gs, th, cr⟩
            -- (P4-34) `NewServer` by the crash-aware law's crash arm, at auth off and no compaction, the key
            -- `srvKeyR ρo γm D` (as the first arm: the law at `hG`, the configuration explicit, `generalize`, `iapply`)
            obtain ⟨hraft, hc0', hch', hlog', hpfx, hΦs, hNx, hslg, hrau, hmlt⟩ := Hρb
            ihave #Hpeers : □ ∀ (pid : w64) (a : GoString),
                ⌜pid ∈ ({ (memberClD c d boot).γ with reg := r } : SrvRaft).vs ∧ pid ≠ memberIdD d i ∧
                  go!"http://" ++ a ∈ dirD d pid⌝ -∗
                http.httpProtoAtG (Gg := hG.goose_globalGS) a (raftProto (netRh γn)) $$ []
            · imodintro
              iintro %pid %a %ha
              rw [hγn]
              iapply (peerFactAt c.net c.γ c.γk d pid a ha.2.2)
              iexact Hpaf
            ihave #Hcci : context.isClosedchanInit (GF := etcdDistGF) $$ []
            · iapply context.isClosedchanInit_of_init
              iPkgInit
            ihave #Pesrv : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
            · iPkgInit
            -- the crash contract's facts of the deployment (`crashLawFacts_dist`)
            have hidd : memberIdD d i ∈ d.ids := by
              rw [hidm']; exact (List.of_mem_zip (gms_zip_mem d i m hm)).2
            obtain ⟨Hpne, Hpnd, Hp0, Hpid, Hplog, Hpdir⟩ := crashLawFacts_dist Hd boot Hbf (memberIdD d i) hidd
            letI : MemStorReg etcdDistGF := ⟨r⟩
            -- the configuration: member `i`'s, auth off (as the first arm)
            iunfold configRepr at Hcfg
            icases Hcfg with ⟨%m', %Hm', -⟩
            obtain ⟨Hm'', Hcv⟩ := Hm'
            obtain rfl : m = m' := Option.some.inj (hm.symm.trans Hm'')
            generalize hcl : cv.Cluster' = cl at Hcv
            subst Hcv
            icases Hpre with ⟨%Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfgc, #Hflc, #Hnp, Htok⟩
            -- (#84 S4) the member's network's HTTP side, from the start's peer facts
            have Hγn0 : γn.N = srvNet ({ (memberClD c d boot).γ with reg := r } : SrvRaft) ∧ γn.dir = dirD d :=
              ⟨by rw [hγn]; rfl, Hγndir⟩
            ihave #Hnet : netHttpOk γn (memberIdD d i) $$ []
            · rw [hγn]
              iapply netHttpOk_of_facts c.net c.γ c.γk d (memberIdD d i) (dirD_ok Hd).1
              isplitr
              · iexact Hpaf
              iexact Hnp
            obtain ⟨Hcfgeq, Hfgp, Hdom, Hct⟩ := Hsc
            rw [memberCfg_off (configOf d m cl) lg cluster pu cu _ Hcls.1] at Hcfgeq
            have hdd : cfg.DataDir' = (memberCfgD d i).DataDir' := by
              rw [Hcfgeq]; simp only [memberCfgD, memberDirCfg, members_getD d i m hm]; rfl
            have hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' := by
              rw [Hcfgeq]; unfold memberCfg; exact srvWalDirOf_lit _
            subst Hcfgeq
            have Hbgo := BootGoD.of_wf Hd
            obtain ⟨-, -, Hnok, Hmlen, Hnlen⟩ := Hd.members
            simp only [typed.maxMembers] at Hmlen
            have HnL : m.name.length ≤ 200 := by
              have h := Hnlen m (List.mem_of_getElem? hm); unfold typed.maxNameLen at h; exact h
            have Hdok : netDirOk (dirD d) := dirD_ok Hd
            have Hmm : m ∈ d.members := List.mem_of_getElem? hm
            have Hpf : addrFits m.peer := by
              refine etcd_dist.addrOk_addrFits (Hd.addrs.2 m.peer ?_)
              unfold Deployment.addrs
              exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, Hmm, by simp⟩)
            have Hcfit : addrFits m.client := by
              refine etcd_dist.addrOk_addrFits (Hd.addrs.2 m.client ?_)
              unfold Deployment.addrs
              exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, Hmm, by simp⟩)
            have Hbc : rafthttp.bootCfg (dirD d) (distPs d) := rafthttp.bootCfg_of_le _ (distPs d)
              (fun f => by rw [dirD_ne_nil Hd, Hbgo.perm.mem_iff])
              (by rw [Hbgo.perm.length_eq, ids_length]; unfold peersMax; exact Nat.le_trans Hmlen (by decide))
            have hblen : boot.length = d.ids.length := by rw [Hbf.boot.1, Hbgo.perm.length_eq]
            have Hbl : (LogEntry.toEntries boot 0).length ≤ 2 ^ 60 := by
              simp [LogEntry.toEntries, hblen, ids_length]; omega
            have Hret : d.cfg.retention = W64 0 := by
              have h := Hcls.2.2
              word
            have Htb : threadBound etcdDistGF ≤ 2 ^ 28 := by rw [h3]; unfold etcdThreads; omega
            have HrbN : receiptBound etcdDistGF ≤ (2 ^ 48 - 1) + 1 := by have := Hrb48; omega
            have HwbN : (2 ^ 48 - 1) + 7 + bootWB ≤ backend.wbInit := by unfold bootWB backend.wbInit; omega
            have HU8 : ∀ k, (M.lookup k).isSome → utf8Valid k := by
              intro k hk
              have h := (Hdom k).1 hk
              rw [peerOf_names] at h
              obtain ⟨mm, hmm, rfl⟩ := List.mem_map.1 h
              exact utf8Valid_of_ascii _ (nameOk_ascii _ (Hnok mm hmm))
            ihave #Hsls' : [∗map] n ↦ sl ∈ M, sl ↦*□ iuOf (gmsD d) n $$ []
            · rw [← iuP_peerOf]; iexact Hsls
            rw [← hdd]
            -- `NewServer` by the one triple's case `(gen, crashed)` (`NewServer.arm.law`), at auth off (`srvModeOk`'s
            -- crashed case: auth off only; the compactor off by `bootContract`'s ties, M3 decision 2), the key `srvKeyR ρo γm D`, the frame `R := emp` (one-spec M3,
            -- 2026-12-06: until then the crash-aware law's crash arm `specArmC_distK`); as the fresh use
            have hNSa : NewServer.armE.law (GF := etcdDistGF) (hG := hG)
                (.gen ⟨inferInstance, inferInstance, inferInstance⟩ ⟨fl, lctx, nh, gs, th, cr⟩ γph γt (srvKeyR ρo γm D)
                  (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
                (.crashed ⟨ρo, S, σ, ix, A, D, mb, Mi⟩) :=
              hNSC ⟨fl, lctx, nh, gs, th, cr⟩ γph γt (srvKeyR ρo γm D) ⟨ρo, S, σ, ix, A, D, mb, Mi⟩
            try rw [show memberCfg
                  { Name' := m.name, Peer' := m.peer, Client' := m.client, Health' := m.health, Cluster' := cl, Token' := d.token,
                    CompactorMode' := d.cfg.compactorMode, Retention' := d.cfg.retention, SnapCount' := d.cfg.snapCount,
                    CatchUp' := d.cfg.catchUp, Auth' := false, CorruptCheckTime' := d.cfg.corruptCheckTime,
                    CompactHashCheckTime' := d.cfg.compactHashCheckTime, InitialCorruptCheck' := d.cfg.initialCorruptCheck, BlockingDefrag' := m.blockingDefrag } lg cluster pu cu
                  (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp) =
                memberCfg
                  { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
                    Client' := (configOf d m cl).Client', Health' := (configOf d m cl).Health', Cluster' := (configOf d m cl).Cluster',
                    Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
                    Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
                    CatchUp' := (configOf d m cl).CatchUp', Auth' := false,
                    CorruptCheckTime' := (configOf d m cl).CorruptCheckTime',
                    CompactHashCheckTime' := (configOf d m cl).CompactHashCheckTime',
                    InitialCorruptCheck' := (configOf d m cl).InitialCorruptCheck', BlockingDefrag' := (configOf d m cl).BlockingDefrag' } lg cluster pu cu
                  (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp) from rfl]
            -- (no-mode N3 m5a) this generation's fresh auth names (every server is built at `.on γa`)
            imod (auth.namesFresh_alloc (GF := etcdDistGF)) with ⟨%γa, Hγa⟩
            have wpNS2 := hNSa (memberCfg
                  { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
                    Client' := (configOf d m cl).Client', Health' := (configOf d m cl).Health', Cluster' := (configOf d m cl).Cluster',
                    Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
                    Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
                    CatchUp' := (configOf d m cl).CatchUp', Auth' := false,
                    CorruptCheckTime' := (configOf d m cl).CorruptCheckTime',
                    CompactHashCheckTime' := (configOf d m cl).CompactHashCheckTime',
                    InitialCorruptCheck' := (configOf d m cl).InitialCorruptCheck', BlockingDefrag' := (configOf d m cl).BlockingDefrag' } lg cluster pu cu
                  (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp))
                ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩
                { (memberClD c d boot).γ with reg := r } (memberIdD d i) ρ E₀ (2 ^ 48 - 1)
                γn (dirD d) .none γl γa iprop(emp)
                ⟨hrau, by
                  have h := lease.bootCfg_lm (lease.bootCfg_of_run (on := false) hslg)
                  rw [h]; decide⟩
            generalize hcfgv : memberCfg
                    { Name' := (configOf d m cl).Name', Peer' := (configOf d m cl).Peer',
                      Client' := (configOf d m cl).Client', Health' := (configOf d m cl).Health', Cluster' := (configOf d m cl).Cluster',
                      Token' := (configOf d m cl).Token', CompactorMode' := (configOf d m cl).CompactorMode',
                      Retention' := (configOf d m cl).Retention', SnapCount' := (configOf d m cl).SnapCount',
                      CatchUp' := (configOf d m cl).CatchUp', Auth' := false,
                      CorruptCheckTime' := (configOf d m cl).CorruptCheckTime',
                      CompactHashCheckTime' := (configOf d m cl).CompactHashCheckTime',
                      InitialCorruptCheck' := (configOf d m cl).InitialCorruptCheck', BlockingDefrag' := (configOf d m cl).BlockingDefrag' } lg cluster pu cu
                    (interface.mkOk go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty.PointerType #fgp) = cfgv at wpNS2 ⊢
            -- (M-1, S5) `bootstrap`'s crash contract from `bootstrap.specCrashContract` at the member's configuration and
            -- URLs, with `bootContract`'s ties: the deployment's facts as for the first start
            -- (`bootPremiseDist_of_specDist`: `BootGoD.go`) and the compactor off (retention 0)
            have hCCi : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ⊢
                MemberDir.bootContract (GF := etcdDistGF)
                  (.gen ⟨inferInstance, inferInstance, inferInstance⟩ ⟨fl, lctx, nh, gs, th, cr⟩ γph γt (srvKeyR ρo γm D)
                    (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc))
                  iprop(emp) cfgv
                  ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩
                  { (memberClD c d boot).γ with reg := r } (memberIdD d i) (2 ^ 48 - 1) (dirD d)
                  (.crashed ⟨ρo, S, σ, ix, A, D, mb, Mi⟩) := by
              haveI : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at h2; omega⟩
              obtain ⟨Hidr, HU⟩ := Hbgo.go (gmOf m) (memberIdD d i) (by rw [hidm']; exact gms_zip_mem d i m hm)
              have Hurls : urlsN (gmsD d) (gmOf m) ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ :=
                ⟨rfl, rfl, fun n => by rw [Hdom n, peerOf_names, ← gms_names], rfl⟩
              obtain ⟨-, hps, -, -, hid, -⟩ := HU _ Hurls
              have Hid : memberIdD d i = bootGo.id cfgv ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ := by
                rw [← hcfgv]; unfold bootGo.id; exact hid.symm
              have Hvs : (memberClD c d boot).γ.vs = distPs d := Hcok.2.2.2.2.2.2.2.1
              have Hps : (memberClD c d boot).γ.vs =
                  bootGo.ps ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ cfgv.InitialClusterToken' := by
                rw [← hcfgv]; show _ = bootGo.ps _ d.token; rw [hps]; exact Hvs
              have Hlog : srvBootLogOk (distPs d) c.γ.boot := by rw [Hγb.1]; exact Hplog
              have Hpdir' : ∀ f ∈ distPs d, ((memBoot c.γ.boot).lookup f).map apply.MemberM.peerURLs = some (dirD d f) := by
                rw [Hγb.1]; exact Hpdir
              have Hrt : cfgv.AutoCompactionRetention' = W64 0 := by
                rw [← hcfgv]; simp only [memberCfg]; simpa [configOf] using Hret
              have Hidr' : bootGo.idRaftOk cfgv ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ := by
                unfold bootGo.idRaftOk; rw [← Hid]; exact Hidr
              have hC := hCC cfgv ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩
                  { (memberClD c d boot).γ with reg := r } (memberIdD d i) (2 ^ 48 - 1) (dirD d) (distPs d)
                  Hvs Hps Hpne Hpnd Hp0 Hpid Hlog Hid Hidr' Hpdir'
              simp only [MemberDir.bootContract]
              iintro #Hp
              isplitr
              · iapply hC
                iexact Hp
              ipureintro
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · exact Hps
              · show (memberClD c d boot).γ.vs ≠ []; rw [Hvs]; exact Hpne
              · show (memberClD c d boot).γ.vs.Nodup; rw [Hvs]; exact Hpnd
              · show W64 0 ∉ (memberClD c d boot).γ.vs; rw [Hvs]; exact Hp0
              · show memberIdD d i ∈ (memberClD c d boot).γ.vs; rw [Hvs]; exact Hpid
              · show srvBootLogOk (memberClD c d boot).γ.vs c.γ.boot; rw [Hvs]; exact Hlog
              · exact Hid
              · exact Hidr'
              · show ∀ f ∈ (memberClD c d boot).γ.vs,
                    ((memBoot c.γ.boot).lookup f).map apply.MemberM.peerURLs = some (dirD d f)
                rw [Hvs]; exact Hpdir'
              · exact Hrt
            iapply wpNS2 $$ [Htok Hids Hwtok Hkvs Hcokm Hrev Hrd Hlw Hrest Hva Hph Hlh Hls Hγa]
            · subst hcfgv
              isplitr
              · iapply (MemberDir.envOk_intro HEnvOff Htb Hrb48 Henv.underQuota Henv.disk)
                isplitr
                · iexact Pesrv
                iexact Hcci
              isplitr
              · iapply (MemberDir.cfgOk_intro (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
                    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
                  ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ { (memberClD c d boot).γ with reg := r }
                  (memberIdD d i) (dirD d) ρ .none (2 ^ 48 - 1)
                  (bootCfgOk_of _ rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl)
                  ⟨rfl, discoveryZero_len, HU8, dirFits_memberDataDir m.name HnL⟩
                  (show mvcc.batchLimitOk (W64 0) from ⟨by simp, by simp [mvcc.rangeLimitMax]⟩)
                  (show v3rpc.etcdMaxRequestBytesOk (uint.nat (W64 1572864)) by
                    simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
                  v3rpc.maxTxnOpsOk_default (raftNode.bootCfg_of _ rfl) (lease.minTTLCfg_of _ rfl rfl rfl hmlt.1 hmlt.2) (storage.openMmapOk_of_quota_zero _ rfl rfl)
                  rfl hwd (fun h => absurd h Hnsn) ⟨fgp, Hfgp, rfl⟩
                  (v3compactor.bootCfg_off _ _ _ Hret)
                  (memberCfg_tokenOk _ _ _ _ _ _)
                  (lease.bootCfg_of_run hslg)
                  hraft Hγb.2 (by show c.γ.boot.length ≤ 2 ^ 60; rw [Hγb.1]; exact Hbl)
                  (peerURLsDir_httpURL _ (memberIdD d i) m.peer Hdok Hdir)
                  (etcdURLsFit_httpURL m.peer Hpf) (etcdURLsFit_httpURL m.client Hcfit) HrbN HwbN)
                isplitr
                · iExactEq Hfg; rfl
                isplitr
                · iExactEq Hflc; rfl
                isplitr
                · iExactEq Hzlg; rfl
                iunfold bootCfgRO
                isplitr
                · iExactEq Hpu; rfl
                isplitr
                · iExactEq Hcu; rfl
                isplitr
                · iExactEq Hclm; rfl
                isplitr
                · iExactEq Hsls'; rfl
                ipureintro; exact fun _ => etcd_dist.advOk_iuOf (by assumption) m (by first | assumption | exact List.mem_of_getElem? (by assumption))
              isplitr
              · iapply hCCi
                iexact Pesrv
              isplitl [Htok]
              · iexact Htok
              -- the crash image held by the generation's keep slot (`srvMemberDir (gen …) (crashed _)`)
              isplitl [Hrest Hva Hph]
              · simp only [srvMemberDir]
                isplitr
                · ipureintro; first | exact ⟨Hrno, Hnsn⟩ | exact Hnsn
                iexists γm, γd'
                isplitr
                · ipureintro; first | exact ⟨rfl, Hsl⟩ | exact ⟨trivial, Hsl⟩ | exact Hsl
                isplitl [Hrest]
                · iExactEq Hrest; rfl
                isplitl [Hva]
                · iexists x; iexact Hva
                isplitr
                · iExactEq Hkinv; rfl
                iexact Hph
              isplitr
              · iexact Hsrl
              isplitl [Hids Hwtok]
              · iapply (srvReqIds_intro_nr ρ E₀ (memberIdD d i) hpfx (Hcok.lm_ne Hkc))
                isplitr
                · iexact Hidc
                isplitr
                · iexact Hpfxi
                isplitr
                · iexact Hidk
                isplitr
                · iexact HNZ0
                isplitl [Hids]
                · iexact Hids
                isplitl [Hwtok]
                · iexact Hwtok
                isplitr
                · iexact Hpmint
                iexact Hrdctx
              isplitl [Hkvs Hcokm Hrev Hrd Hlw]
              · iapply (MemberDir.kvMember_intro ρ E₀ hc0' hch' hlog' hNx)
                isplitr
                · (try simp only [kvInvM_false])
                  iexact Hkvinv
                isplitl [Hkvs]
                · iexact Hkvs
                isplitl [Hcokm]
                · iexact Hcokm
                isplitl [Hrev]
                · iexact Hrev
                isplitl [Hrd]
                · iexact Hrd
                iexact Hlw
              isplitl [Hlh Hls]
              · iapply (lease.lessorFresh_intro γl)
                isplitl [Hlh]
                · iexact Hlh
                iexact Hls
              isplitl [Hγa]
              · iexact Hγa
              isplitr
              · iapply (rafthttp.memberNet_intro γn _ _ (memberIdD d i) (dirD d) Hγn0.1 Hγn0.2 Hdok
                  (by show rafthttp.bootCfg (dirD d) (memberClD c d boot).γ.vs; rw [Hcok.2.2.2.2.2.2.2.1]; exact Hbc))
                isplitr
                · iexact Hnet
                rw [hγn]
                iapply (peerAddrsOk_of_facts c.net c.γ c.γk d)
                isplitr
                · iexact Hpaf
                iexact Hnp
              iempintro
            subst hcfgv
            -- (#99 boot8) `NewServer.armE.law`'s continuation: at the Exist answer `rb`, `NewServer`'s triple
            iintro %rb Hwp
            iapply HΦe
            iintro %Φ' HΦ'
            iapply wp_wand $$ Hwp
            iintro %v ⟨%srv, %err, %hv, Hres⟩
            subst hv
            -- the post: the error arm as is; on success, `isServerBuiltC` from the built part at the start point
            -- (`srvBuiltS` at `startKV _ A'`) and the stop's slot (`srvStop.slot_intro`), into
            -- `memberBuiltLK true` (its `x₀` is `startKV ρ.rd.kv A'`)
            icases Hres with ⟨-, (⟨⟨%Hsn, %Herr⟩, Htok, -⟩ | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ,
              %at₀, %A', %D', %k0, %HE, Hbuilt, Hserved, Hnetup, Hlrun, Hkeep, -⟩)⟩
            · iapply HΦ'
              ileft
              isplitr
              · ipureintro; exact Herr
              iexact Htok
            subst Herr
            obtain ⟨HEa, HEam, HEl, -⟩ := HE
            iunfold MemberDir.srvServed at Hserved
            icases Hserved with ⟨Hstk, #Hwb, Hserve, Hsv, Hmon, HCR, Hrc, #Hcca, -⟩
            iunfold MemberDir.netUp at Hnetup
            icases Hnetup with ⟨#Hnm, Htokp, HServeR⟩
            iunfold MemberDir.srvLeaseRun at Hlrun
            icases Hlrun with ⟨⟨%recs, %ls, %mt, -, Hli⟩, -⟩
            icases (BI.persistent_entails_left (lease.srvInvAt_peerRt srv E _ _)) $$ Hli with ⟨Hli, #Hprt⟩
            ihave Hlr : srvLeaseRd srv E .none $$ [Hli]
            · iapply (srvLeaseRd_of_srvInvAt srv E true _) $$ Hli
            -- (#99 boot8) the storage facts of `srvCheckFacts`, kept from the built row (`srvBuiltRC_storage`)
            iunfold MemberDir.srvBuiltS at Hbuilt
            icases CorruptionCheck.srvBuiltRC_storage (by rw [hch']; rfl) $$ Hbuilt with ⟨Hbuilt, #Hst⟩
            icases Hst with ⟨#Hai, #Hsi⟩
            ihave Hsb : isServerBuiltC (.on γa) srv γA ci TM E ρ ρ.rd k0
                (srvErM ρ E₀ (W64 0) (W64 0) (MemberDir.startKV ρ.rd.kv A') (memberIdD d i) (srvTrKey γn γk)
                  (srvTrStopK γk))
                γrn b (W64 0) at₀ (W64 0) (MemberDir.startKV ρ.rd.kv A') (2 ^ 48 - 1)
                (rnWalTokLM true γrn (srvRAddr srv)) $$ [Hbuilt Hkeep]
            · iunfold isServerBuiltC
              isplitl [Hbuilt]
              · iExactEq Hbuilt; rfl
              iapply (srvStop.slot_intro srv _ E γrn γk _ rfl) $$ Hkeep
            iunfold srvMonitorCfg at Hmon
            icases Hmon with ⟨#Hmc, #Hmd, #Hmf, Hlgm, #Hmw⟩
            -- (#99 boot8, 2026-12-19) the corruption checks' resources, from the post's raw materials and serving stock
            -- (`srvCorruptRes_initCheck`, as the X04 arm): the running monitors' for the row, and the initial check, which
            -- borrows a store token from the stock and gives it back before the row is built (valid at either `Exist` answer)
            have hmemOf : v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd :=
              ⟨by rw [hraft]; try rfl, Hkc.1.2.1, Hkc.1.2.2.1, Hkc.1.2.2.2.1⟩
            ihave #Hcf : CorruptionCheck.srvCheckFacts srv E (dirD d) ⟨c.γ, [], W64 0⟩ c.γk ρ.rd $$ []
            · -- (#99 boot8) the peers clause: mux's tie and length step, the directory from the start's peer facts
              iapply (CorruptionCheck.srvCheckFacts_of_dir γn
                  (CorruptionCheck.hkvProtoLen_net γn) srv E (dirD d) _ _ ρ.rd
                  (by rw [hγn]; exact etcd_dist.memberNet_htie c.net (dirD d) c.γ c.γk))
              iframe Hcci Hprt Hai Hsi
              isplitr
              · iPkgInit
              iapply (CorruptionCheck.peerDirOk_of_addrs γn (dirD d) Hγndir Hdok)
              rw [hγn]
              iapply (peerAddrsOk_of_facts c.net c.γ c.γk d)
              isplitr
              · iexact Hpaf
              iexact Hnp
            icases CorruptionCheck.srvCorruptRes_initCheck (hCL ⟨fl, lctx, nh, gs, th, cr⟩).1 srv E (dirD d)
                ⟨c.γ, [], W64 0⟩ c.γk ρ.rd hmemOf $$ [HCR Hstk] with ⟨Hcres, Hic⟩
            · iframe Hcf HCR Hstk
            iapply HΦ'
            iright
            isplitr
            · ipureintro; rfl
            isplitl [Htok]
            · iexact Htok
            iexists ρ, E₀, γl
            isplitr
            · ipureintro; exact ⟨⟨Hkc.1, hmemOf⟩, trivial⟩
            iright
            iapply Hic
            iintro Hstk
            ihave HmonR : srvMonitorsRun srv E ρ.rd true $$ [Hcres Hstk]
            · iapply (CorruptionCheck.srvMonitorsRun_of_res srv E ρ.rd
                  (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)) (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) bch
                  rfl rfl (by exact Hct) rfl HLv)
              iframe Hcres Hstk
              isplitr
              · iExactEq Hmc; rfl
              isplitr
              · iExactEq Hmd; rfl
              isplitr
              · iExactEq Hmf; rfl
              isplitr
              · iexact Hfgc
              iExactEq Hmw; rfl
            iunfold memberBuiltLK
            iexists γA, ci, TM, E, γrn, b, memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
                (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp), τ,
              (srvErM ρ E₀ (W64 0) (W64 0) (MemberDir.startKV ρ.rd.kv A') (memberIdD d i) (srvTrKey γn γk)
                (srvTrStopK γk)), at₀, (W64 0), MemberDir.startKV ρ.rd.kv A', γa, k0
            isplitr
            · ipureintro; exact ⟨HEa, HEam, hrau, rfl, ⟨rfl, rfl⟩, rfl, HEl, rfl⟩
            isplitr
            · iexact Hwb
            isplitl [Hsb]
            · iexact Hsb
            isplitl [Hserve]
            · iExactEq Hserve; rfl
            isplitl [Hsv]
            · iexact Hsv
            isplitl [HmonR]
            · iexact HmonR
            isplitl [Hlgm]
            · iexact Hlgm
            isplitl [Hrc]
            · iexact Hrc
            isplitr
            · iexact Hnm
            isplitl [Htokp]
            · iexact Htokp
            isplitl [HServeR]
            · simp only [memberPeerServeRes, Bool.false_eq_true, ↓reduceIte]
              iexact HServeR
            isplitl [Hlr]
            · iexact Hlr
            -- (#84 part 2, B) the TLS fallback off: `memberCfg` leaves `ClientCertAuthEnabled` false
            iExactEq Hcca <;> rfl
        · imod Htkb2 with Htkb2
          iexfalso
          iapply token_exclusive (GF := etcdDistGF) γb $$ Htkb Htkb2
        · imod Hcr with Hcr
          iexfalso
          iapply notCrashed_crashed (GF := etcdDistGF) $$ Hnc Hcr
      iapply (server.MainLogger.wp_runC (server.proxyEnvSet.wp_proof os.Getenv.wp_linked)
          server.inCluster.wp_proof (server.serverConfig.wp_proof (server.featureGate.wp_proof etcdstart.features.wp_NewDefaultServerFeatureGate featuregate.featureGate.OverrideDefault.wp_proof))
          config.ServerConfig.wp_WALDir EtcdServer.CorruptionChecker.wp_proof
          (EtcdServer.wp_StartPool (hCL ⟨fl, lctx, nh, gs, th, cr⟩).2) (net.Listen.wp_proofProto _root_.Perennial.net.Listen.wp_proof)
          NewPeerHandler_dist.wp_proof PeerServe_dist.wp_proofG EtcdServer.ReadyNotify.wp_proof
          (server.holdForever.wp_proof time.Sleep.wp_proof) Hrb48 HLv Hmux true (fun _ => True) cv lg d i m c.γ γn (memberIdD d i) .none
          (c.view false) HγnN0 Hγndir Hwf hm Hdir hServeC
          -- (#99 boot8, design (b)) the peer hashKV route's answer contract: the cluster's, its source at the row's
          -- `memberOf` (`hkvAnsSrc_member`)
          (ReqOK := fun ρ => kvCongr ρ.rd.kv (c.view false).kv ∧ v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd)
          (hReq := fun _ h => h.1)
          (Hk := CorruptionCheck.hkvMemberAns ⟨c.γ, [], W64 0⟩ c.γk)
          (HγnHk := by rw [hγn]; exact etcd_dist.memberNet_htie' c.net (dirD d) c.γ c.γk)
          (hSrc := fun s E ρ ρ0 h he => hkvAnsSrc_member (mvcc.api.mvccApi_persistent_law_holds) _ _ s E ρ
            (by rw [he]; exact h.2)
            (by rw [show c.γk.ch0 = apply.alarmChain true false false from Hcok.2.2.2.2.2.1]; rfl))) $$ [Htok HNS]
      · iframe; iframe #
        iExactEq Hat; rw [members_getD d i m hm, Hcls.1]
      iexact HΦ
    wp_apply (etcd_dist.server.MainDeployment.wp_runR zap.NewNop.wp_proof iprop(⌜d.WellFormed⌝ -∗ Rg) v d i
        (fun lg => etcd_dist.server.MainDeploymentLogger.wp_runR wp_WellFormed etcd_dist.server.ConfigOf.wp_proof Rg v d i m lg hm Hfips
          (hML lg))) $$ [Htok Htkb Hlc4]
    · iframe; iframe #
      iintro -
      iunfold Rg
      iunfold memberCrash.memberClusterFacts
      isplitr
      · iexact Hdf
      isplitr
      · iexact Hcf
      iframe Htkb Hlc4
      iunfold memberCrash.memberGenSlot
      iexact Hslot
    ipureintro
    rfl
  -- the crash handler: the generation slot's step (`memberKeepS_of_genSlot`), then the crash law
  iintro %L' %V' #Hcr Hosi Hrest Hic Hgs' Hlc
  imod memberCrash.memberKeepS_of_genSlot (memberClD c d boot) (memberCfgD d i) (memberIdD d i) KeepB KeepBc γh γb
    ⟨fl, lctx, nh, gs, th, cr⟩ $$ [Hcf Hlc Hcr Htkh] with ⟨Hlc, Hk⟩
  · iframe Hlc Hcr Htkh
    isplitl []
    · iunfold memberCrash.memberClusterFacts; iexact Hcf
    iunfold memberCrash.memberGenSlot
    iexact Hslot
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  have eO : Fs.osInv (L := ⟨fl', lc', nh', gs', th', cr'⟩) = Fs.osInv (L := ⟨fl', lctx, nh', gs', th', cr'⟩) := by
    unfold Fs.osInv; rfl
  have eF : Fs.gooseOsGS (L := ⟨fl', lc', nh', gs', th', cr'⟩) = Fs.gooseOsGS (L := ⟨fl', lctx, nh', gs', th', cr'⟩) :=
    rfl
  have eI : etcdIdCrashRest idIssue_crash_interp ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩ =
      idIssueCrashStart (gooseIdIssueGS (L := ⟨fl, lctx, nh, gs, th, cr⟩))
        (gooseIdIssueGS (L := ⟨fl', lctx, nh', gs', th', cr'⟩)) :=
    rfl
  rw [eO, eF, eI] at *
  -- the crash law at the new generation taken at the statement's context (`atCtx L'`: the same resources)
  ihave Hrest : Fs.crashRest etcdCQ (Fs.gooseOsGS (L := ⟨fl, lctx, nh, gs, th, cr⟩))
      (Fs.gooseOsGS (L := ⟨fl', lctx, nh', gs', th', cr'⟩)) [] false V' $$ [Hrest]
  · iexact Hrest
  ihave Hic : idIssueCrashStart (gooseIdIssueGS (L := ⟨fl, lctx, nh, gs, th, cr⟩))
      (gooseIdIssueGS (L := ⟨fl', lctx, nh', gs', th', cr'⟩)) $$ [Hic]
  · iexact Hic
  ihave Hosi : Fs.osInv (L := ⟨fl', lctx, nh', gs', th', cr'⟩) $$ [Hosi]
  · iexact Hosi
  imod hcrash ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ V' rfl rfl $$ Hk Hlc Hcr Hrest Hic Hosi with Hg'
  imodintro
  iunfold memberPcD
  iframe Hdf
  iunfold memberPc
  iframe Hg' Hgs'

/-- **`EtcdBootC` at the well-formed deployments of a class `P`** (as `EtcdBootNCAt`, `TopLevelRobustness.lean`):
`EtcdBootC`'s body with `P d` one more hypothesis. -/
def EtcdBootCAt (P : Deployment → Prop) : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (_Hd : d.WellFormed) (_HP : P d) (σs σc σn : List state)
    (_Hp : BootPremises d σs σc σn)
    (_Hfips : crypto.fips140.GodebugFips140Off) (_Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1"),
    letI := etcdNetExtsCrashInterpD4b
    ∀ [GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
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
          [∗list] j ↦ _m ∈ clients d σc ++ nodeMachines d σn, Ps j

end crash

end etcd_dist
end EtcdGrove
end Perennial

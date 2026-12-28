/- Lean-first (no Rocq counterpart).

# `etcd/dist/bootonly`: the boot-only crash statement's proof (#92 M3)

The skeleton of `etcd_robust` over the member-disk facade: every member runs `server.MainBootOnly` (`bootOnlyProg`,
`Spec/.../dist/bootonly/BootOnlyDefs.lean`) on a machine that may crash and restart, through a generic realization of the facade.
`etcd_bootonly_robust.spec` (`Spec/.../dist/bootonly/TopLevelRobustness.lean`) is proved from theorem A's open laws
but `Serve` (`BootOnlyOpenLaws`), a hypothesis; no `sorry` (`#print axioms etcd_bootonly_robust_of_laws`: the
trust-boundary axioms only, 2026-12-09).

Named `BootOnlyRobust.lean`, not `TopLevelRobustness.lean`, while it rests on that hypothesis: `etc/proof_roots.py`
takes every `Proof/**/TopLevelRobustness.lean` as a root of the trust-base report. Renamed when it is discharged.

- `MainBootOnly.wp_proofR`: `member_crash_boot_R` (`ThmA.lean`) for `bootOnlyProg`: the same generation slot, (2) `boot`
  and (4) `newServer` at the `NewServer` step, the same crash handler ((3) and (5)); the run is `MainBootOnly`'s, which
  returns after `NewServer` (its built server dropped), so no `Start`, no peer listener, no `Serve`.
- `clusterStartBootOnly_R`, `etcdBootOnly_R`: `clusterStartDCC_R` and `etcdBootCOff_R` for `bootServers` and no stable
  machine, **over every realization `I` with `MemberDiskI.Laws`**, on a deployment of theorem A's class (`Hd`, `Hcls`,
  as `etcdBootCOff_R`).
- `bootOnlyBadWp`: on any other deployment, `MainBootOnly` returns at its Go checks (`deployment.WellFormed`,
  `server.bootOnlyClass`), before using a file or the network.
- `etcdBootOnly_viaSlot`: `etcdBootOnly_R` at today's slot, closed by `I_slot_laws`. The component realization
  (`I_comp`, `I_comp_laws`) is to close it later instead.
- `etcd_bootonly_robust_of_laws`: the statement, by the deployment's case (as `etcd_safe_of_boot`): of the class over
  `etcdBootOnly_viaSlot`, otherwise over `bootOnlyBadWp`; then `robust_of_dist_crash_adequacy_etcdNet` and
  `etcdNetExts_robust_stall`. The statement has no premise on the deployment: `Hd` and `Hcls` come from the Go checks.

Listed in `etc/tier-linking.txt` (it applies `ThmA`'s and `SlotRealize`'s linking theorems and linked callees).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.featureGate
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.HostLaw
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__OverrideDefault
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.bootonly.TopLevelRobustness
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.bootonly.DiscoveryCase
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootBad
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.bootOnlyClass
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.SlotRealize
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NetExtsCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.EnvTransfer
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.ServerConfigPlain

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section crash

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

set_option maxHeartbeats 6400000 in
/-- **A member's boot-only program over the interface** (`member_crash_boot_R` for `bootOnlyProg`): safe in every
generation from `memberPcRD`, over the interface `I`'s laws for the member (`hLaws`); no `Serve` hypothesis. -/
theorem MainBootOnly.wp_proofR [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (Hdisc : d.discovery = []) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d) (env : GoString → GoString)
    (HEnv : env go!"ETCD_VERIFY" = go!"") (Hbl : env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off)
    (c : ClusterNames) (i : Nat) (m : Member) (hm : d.members[i]? = some m)
    (Hcok : memberClOk (memberClD c d boot))
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : Robust.MemberDiskI etcdDistGF) (hLaws : Robust.MemberDiskI.LawsB0 I c d boot i)
    (hhost : netutil.GetDefaultHost.law) :
    letI := etcdNetExtsCrashInterpD4b
    Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps (bootOnlyProg d i)
      env (Robust.memberPcRD (GF := etcdDistGF) I c d boot i) := by
  -- the laws taken out before the generations' contexts are in scope (a context variable is a local instance)
  have hRC := hLaws.restCrash
  have hCR := hLaws.crash
  intro L hL hE h1 h2 h3
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩
  -- (env80, lean's pin) `ETCD_VERIFY` off in this generation's process, from its environment `env`
  have HEnvOff : EtcdVerifyOff (GF := etcdDistGF) := etcdVerifyOff_of_env ((congrFun hE _).trans HEnv)
  iintro HP Htok
  iunfold Robust.memberPcRD at HP
  icases HP with ⟨Hpc, #Hdf⟩
  iunfold Robust.memberPcR at Hpc
  icases Hpc with ⟨Hg, Hgs⟩
  -- the cluster's facts copied out of `memberGenR` (persistent), for the crash handler
  iunfold Robust.memberGenR at Hg
  icases Hg with ⟨#Hcf, Hg⟩
  -- the generation slot over the interface, its token `γh` to the crash handler, the run's token `γb`
  imod token_alloc (GF := etcdDistGF) with ⟨%γh, Htkh⟩
  imod token_alloc (GF := etcdDistGF) with ⟨%γb, Htkb⟩
  imod inv_alloc Robust.memberRobustN ⊤ (iprop(Robust.memberGenR I (memberClD c d boot) ⟨fl, lctx, nh, gs, th, cr⟩ ∨
    (£ Robust.crashCredits ∗ token (GF := etcdDistGF) γb ∗ ∃ γm : GName, I.keep γm ⟨fl, lctx, nh, gs, th, cr⟩) ∨
    (crashed (hC := cr) ∗ token (GF := etcdDistGF) γh))) $$ [Hg] with #Hslot
  · inext; ileft; iunfold Robust.memberGenR; iframe Hcf Hg
  imodintro
  isplitl [Htok Hgs Htkb]
  · -- the run: the generation slot holds `memberGenR`; the `NewServer` step opens it, runs (2) and closes it at
    -- the booted arm
    -- (P4-17) the package's registration rights, its initialization, the deployment's literal, then
    -- `MainBootOnly`'s run `hMBO`
    imod (prometheus.regKeys_alloc (GF := etcdDistGF) server.regQs server_regQsOk) with ⟨%γreg, Hregs⟩
    letI : prometheus.PromRegGS etcdDistGF := ⟨γreg⟩
    ihave Hns := prometheus.idToks_regsFree (GF := etcdDistGF) server.regQs $$ Hregs
    ihave Hown := ownInitializing_of_empty (server.getIsPkgInit (GF := etcdDistGF)) $$ Hgs
    unfold bootOnlyProg
    wp_apply (server.wp_initialize' Hfips ((congrFun hE _).trans Hbl) hhost _ server.getIsPkgInit_wf) $$ [Hown Hns] as ⟨Hown, #Hpkg⟩
    · iframe
    -- the package state given up: the program's start is over (`startOver`)
    ihave Hown := (ownInitializing_lb server.getIsPkgInit) $$ Hown
    iapply fupd_wp
    imod (startOver_intro ⊤ server.getIsPkgInit ∅) $$ Hown with #Hover
    imodintro
    wp_bind (deploymentLit d)
    -- (P4-21, B4R-10) the literal's six later credits, for the generation slot's opening at `NewServer`
    iapply wp_deploymentLit_lc10
    iintro %v #Hrepr Hlc4
    -- what `MainLogger`'s run takes of the generation: its address facts, the cluster's facts, the generation slot
    let Rg : IProp etcdDistGF := iprop(memberDistFacts (GF := etcdDistGF) c d boot i ∗
      memberCrash.memberClusterFacts (GF := etcdDistGF) (memberClD c d boot) ∗
      Robust.memberGenSlotR I (memberClD c d boot) γh γb ⟨fl, lctx, nh, gs, th, cr⟩ ∗
      token (GF := etcdDistGF) γb ∗ £ 10 ∗ startOver)
    -- `MainBootOnly(d, i)`: the deployment's check, member `i`'s configuration, the proxy and cluster checks, a
    -- logger, the configuration, then `NewServer`'s step over the generation slot (as `member_crash_boot_R`'s), and
    -- it returns: the built server (`memberBuiltLK`) and the goroutines `NewServer` started are left as they are
    have hMBO : {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        threadTok ∗ deploymentRepr (GF := etcdDistGF) v d ∗ Rg }}
        (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainBootOnly)) (Val #v))
          (Val #(W64 i)))
        {{ RET #(); True }} := by
      wp_start as ⟨Htok, #Hrepr, HRg⟩
      iunfold Rg at HRg
      icases HRg with ⟨#Hdf, #Hcf', Hslot', Htkb, Hlc4, #Hover⟩
      ihave #Hpk : isPkgInit (PROP := IProp etcdDistGF)
          pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server $$ []
      · iPkgInit
      ihave #Pdep : isPkgInit (PROP := IProp etcdDistGF)
          pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment $$ []
      · iPkgInit
      ihave #Pzap : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_uber_org.zap $$ []
      · iPkgInit
      ihave #Ptl : isPkgInit (PROP := IProp etcdDistGF) pkg_id.internal.testlog $$ []
      · iPkgInit
      ihave #Pesrv : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
      · iPkgInit
      ihave #Pes : isPkgInit (PROP := IProp etcdDistGF)
          pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart $$ []
      · iPkgInit
      (try wp_auto)
      -- `deployment.WellFormed(d) != nil`: false
      wp_apply (wp_WellFormed v d Hfips) $$ [] as %err %Herr
      · iframe #
      cases err with
      | ok ei =>
        repeat' (first
          | wp_if_destruct
          | wp_auto)
        iapply HΦ; itrivial
      | nil =>
      obtain ⟨-, Hnnd, -, hlen, -⟩ := Hd.members
      have hlen64 : d.members.length ≤ typed.maxMembers := hlen
      have hlen1000 : d.members.length ≤ 1000 := by unfold typed.maxMembers at hlen; exact hlen
      have hi : i < d.members.length := (List.getElem?_eq_some_iff.1 hm).1
      ihave #Hrepr' : deploymentRepr (GF := etcdDistGF) v d $$ []
      · iexact Hrepr
      iunfold deploymentRepr at Hrepr
      icases Hrepr with ⟨#Hmem, %Htok', %Hcfg0, #Hwl, %ss, #Hnd, #Hns, -⟩
      ihave %Hsl := ownSlice_len $$ Hmem
      have hsl := Hsl.1
      rw [List.length_map] at hsl
      repeat' (first
        | wp_if_destruct
        | wp_auto)
      -- `!bootOnlyClass(d)`: return (the class holds here, `Hcls`, but the run needs only the call's spec)
      wp_apply (server.bootOnlyClass.wp_proof v d) $$ [] as %bcl -
      · iexact Hrepr'
      cases bcl
      · simp only [Bool.not_false]
        (try wp_auto)
        iapply HΦ; itrivial
      simp only [Bool.not_true]
      -- `i < 0 || i >= len(d.Members)`: false
      repeat' (first
        | wp_if_destruct
        | wp_auto)
      · exfalso; word
      · exfalso; word
      -- `c := ConfigOf(d, i)`
      wp_apply (etcd_dist.server.ConfigOf.wp_proof Deployment.DiscoveryService.wp_proof Deployment.Endpoints.wp_proof v d i m hm hlen64) $$ [] as %cv #Hcfg0
      · iexact Hrepr'
      ihave #Hcfg := configReprAt_none (GF := etcdDistGF) Hdisc $$ Hcfg0
      (try wp_auto)
      ihave #Hcfg' : configRepr (GF := etcdDistGF) cv d i $$ []
      · iexact Hcfg
      iunfold configRepr at Hcfg'
      icases Hcfg' with ⟨%m', %Hm'', #Hcl⟩
      -- `proxyEnvSet()`: return if set
      wp_apply (server.proxyEnvSet.wp_proof os.Getenv.wp_linked) $$ [$Ptl] as %bp Hnp
      cases bp
      rotate_left
      · (try wp_auto)
        iapply HΦ; itrivial
      try simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hnp with #Hnp0
      ihave #Hnp := noProxyEnv_intro $$ [$Hnp0 $Hover]
      (try wp_auto)
      -- `!inCluster(c)`: return
      wp_apply (server.inCluster.wp_proof cv (d.members.map peerOf)) $$ [] as %bc -
      · iexact Hcl
      cases bc
      · simp only [Bool.not_false]
        (try wp_auto)
        iapply HΦ; itrivial
      simp only [Bool.not_true]
      (try wp_auto)
      -- `serverConfig(c, zap.NewNop())`
      wp_apply zap.NewNop.wp_proof as %lg #Hzlg
      (try wp_auto)
      wp_apply (server.serverConfig.plain (server.serverConfig.wp_proof (server.featureGate.wp_proof etcdstart.features.wp_NewDefaultServerFeatureGate featuregate.featureGate.OverrideDefault.wp_proof)) cv
          (d.members.map peerOf) lg (by rw [peerOf_names]; exact Hnnd) (by rw [Hm''.2]; rfl)) $$ []
        as %cfg ⟨%cluster, %M, %pu, %cu, %fgp, %Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfic, #Hfgc, #Hflc, -⟩
      · iframe #
      ihave #Hcfe : etcdstart.clusterFacts (GF := etcdDistGF) (memberClD c d boot).γ (memberClD c d boot).γk
          (memberClD c d boot).issued (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs
          (memberClD c d boot).gen $$ []
      · iunfold memberCrash.memberClusterFacts at Hcf'
        iexact Hcf'
      ihave #Hnbg : nodeBootG c.γ.cl srvClusterN (distPs d) (distCtxs d) (d.ids.getD i (W64 0))
          (LogEntry.toEntries boot 0) $$ []
      · iunfold memberDistFacts at Hdf
        icases Hdf with ⟨-, -, #Hnbg⟩
        iexact Hnbg
      -- the `NewServer` step: at the step, with `notCrashed`, open the generation slot; the booted arm is excluded by
      -- the run's token `γb`, the crashed arm by `notCrashed`; the unbooted arm's later stripped by a credit, then (2)
      -- `boot` at `⊤ \ memberRobustN`, the slot closed at its booted arm with the keep, then (4) `newServer`
      -- (batch 3, L8) the step's row: the interface's built row at the names the slot held (dropped below:
      -- `MainBootOnly` returns after `NewServer`)
      -- (#99 boot9) `MainBootOnly` calls `NewServer` directly (no `wal.Exist`): the step without it, `Robust.nsStepB0`
      ihave HNS : Robust.nsStepB0 (GF := etcdDistGF) (hG := hG)
          (fun srv ρ E₀ γl => iprop(∃ x : GName × Perennial.EtcdGrove.Robust.MemberDur, I.built x.1 ⟨fl, lctx, nh, gs, th, cr⟩ x.2 srv ρ E₀ lg
            (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) (memberIdD d i) .none γl))
          (fun _ => True) cv lg (d.members.map peerOf) (c.view false) $$ [Hslot' Htkb Hlc4]
      · iunfold Robust.nsStepB0
        iintro %cfg %cluster %M %pu %cu %fgp %bch %Φ' Hpre HΦ'
        iapply (wp_notCrashed_acc _ _ rfl)
        iintro Hnc
        iunfold Robust.memberGenSlotR at Hslot'
        iinv Hslot' with Hs Hclose
        all_goals try exact (show (↑Robust.memberRobustN : CoPset) ⊆ ⊤ from fun _ _ => CoPset.mem_full)
        icases Hs with (Hg | ⟨-, Htkb2, -⟩ | ⟨Hcr, -⟩)
        · icases (lc_split (n := 9) (m := 1)).1 $$ Hlc4 with ⟨Hlc5, Hl1⟩
          imod lc_fupd_elim_later (E := ⊤ \ ↑Robust.memberRobustN) $$ Hl1 Hg with Hg
          iunfold Robust.memberGenR at Hg
          icases Hg with ⟨-, %γm, %ds, Hd, Hp⟩
          icases (lc_split (n := 4) (m := 5)).1 $$ Hlc5 with ⟨Hlc4', Hl1'⟩
          ihave #Hpp : isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto $$ []
          · iPkgInit
          imod (hLaws.boot ⟨fl, lctx, nh, gs, th, cr⟩ γm ds) $$ Hpp Hcfe [] Hd Hp Hlc4' Hnc with ⟨Hnc, Hcode, Hkeep⟩
          · iExactEq Hnbg; rfl
          imod Hclose $$ [Hl1' Htkb Hkeep] with -
          · inext; iright; ileft
            iframe Hl1' Htkb
            iexists γm
            iexact Hkeep
          imodintro
          iframe Hnc
          ihave Hns := (hLaws.newServer0 ⟨fl, lctx, nh, gs, th, cr⟩ γm ds cv lg rfl h3 HEnvOff) $$
            Hpk Hzlg Hcfg Hdf Hcfe [Hcode]
          · simp only [if_neg (by decide : lease.Mode.none ≠ lease.Mode.revocable)]; iexact Hcode
          iunfold Robust.nsStepB0 at Hns
          iapply Hns $$ %cfg %cluster %M %pu %cu %fgp %bch %Φ' Hpre
          iintro %srv %err Hr
          iapply HΦ'
          icases Hr with (Hr | ⟨%he, Ht, %ρ, %E₀, %γl, %hc, Hb⟩)
          · ileft; iexact Hr
          iright
          isplitr
          · ipureintro; exact he
          isplitl [Ht]
          · iexact Ht
          iexists ρ, E₀, γl
          isplitr
          · ipureintro; exact ⟨hc.1.1, hc.2⟩
          icases Hb with (⟨%hrb, Hb⟩ | Hb)
          · ileft
            isplitr
            · ipureintro; exact hrb
            iexists (γm, ds)
            iexact Hb
          iright
          iapply (srvInitCheckOk_mono_upd srv _ _) $$ [Hb]
          isplitl [Hb]
          · iexact Hb
          iintro Hq
          imodintro
          iexists (γm, ds)
          iexact Hq
        · imod Htkb2 with Htkb2
          iexfalso
          iapply token_exclusive (GF := etcdDistGF) γb $$ Htkb Htkb2
        · imod Hcr with Hcr
          iexfalso
          iapply notCrashed_crashed (GF := etcdDistGF) $$ Hnc Hcr
      iunfold Robust.nsStepB0 at HNS
      wp_apply HNS $$ [Htok] as %srv %err Hres
      · isplitr
        · -- (#99 boot9) the corruption check's period is non-negative (`WellFormed`'s rule, f8b106da6e0)
          ipureintro; exact ⟨Hsc.1, Hsc.2.1, Hsc.2.2, by rw [Hm''.2]; simpa [configOf] using Hd.checkPeriods.1⟩
        iframe
        iframe #
      icases Hres with (⟨%Herr', Htok⟩ | ⟨%Herr', Htok, %ρ, %E₀, %γl, %Hγn, Hmb⟩)
      · -- `NewServer` failed: return
        cases err with
        | nil => exact absurd rfl Herr'
        | ok ei => ?_
        (try wp_auto)
        iapply HΦ; itrivial
      -- `NewServer` succeeded: return, the built server dropped
      subst Herr'
      (try wp_auto)
      iapply HΦ; itrivial
    wp_apply hMBO $$ [Htok Htkb Hlc4]
    · iframe; iframe #
      iunfold Rg
      iunfold memberCrash.memberClusterFacts
      isplitr
      · iexact Hdf
      isplitr
      · iexact Hcf
      iframe Htkb Hlc4 Hover
      iunfold Robust.memberGenSlotR
      iexact Hslot
    ipureintro
    rfl
  -- the crash handler: the generation's context, then the generation slot opened with the handler's token and
  -- `crashed`, closed on its crashed side; (3) from the booted arm's keep, (5) from the unbooted arm's disk
  iintro %L' %V' #Hcr Hosi Hrest Hic Hgs' Hlc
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
  ihave Hrest : Fs.crashRest etcdCQ (Fs.gooseOsGS (L := ⟨fl, lctx, nh, gs, th, cr⟩))
      (Fs.gooseOsGS (L := ⟨fl', lctx, nh', gs', th', cr'⟩)) [] false V' $$ [Hrest]
  · iexact Hrest
  ihave Hic : idIssueCrashStart (gooseIdIssueGS (L := ⟨fl, lctx, nh, gs, th, cr⟩))
      (gooseIdIssueGS (L := ⟨fl', lctx, nh', gs', th', cr'⟩)) $$ [Hic]
  · iexact Hic
  ihave Hosi : Fs.osInv (L := ⟨fl', lctx, nh', gs', th', cr'⟩) $$ [Hosi]
  · iexact Hosi
  iinv Hslot with Hs Hclose
  all_goals try exact (show (↑Robust.memberRobustN : CoPset) ⊆ ⊤ from fun _ _ => CoPset.mem_full)
  icases Hs with (Hg | ⟨Hl1, -, Hb⟩ | Htk2)
  · -- unbooted: (5), the disk at rest under its later, with the handler's credit
    imod Hclose $$ [Htkh] with -
    · inext; iright; iright; iframe Hcr Htkh
    iunfold Robust.memberGenR at Hg
    icases Hg with ⟨-, Hg⟩
    imod (hRC ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ V' rfl rfl) $$
      Hcf Hg Hlc Hcr Hrest Hic Hosi with ⟨%γm, %ds', Hd', Hp'⟩
    imodintro
    iunfold Robust.memberPcRD
    isplitl [Hd' Hp' Hgs']
    · iunfold Robust.memberPcR
      isplitl [Hd' Hp']
      · iunfold Robust.memberGenR
        isplitr
        · iexact Hcf
        iexists γm, ds'
        isplitl [Hd']
        · iexact Hd'
        iexact Hp'
      · iexact Hgs'
    · iexact Hdf
  · -- booted: the slot's credit strips the later, then (3) with the handler's credit
    imod Hl1 with Hl1
    -- (F10) the slot's deposit: one strips the later, four go to (3) with the handler's credit
    icases (lc_split (n := 1) (m := 4)).1 $$ Hl1 with ⟨Hl1, Hl4⟩
    imod lc_fupd_elim_later (E := ⊤ \ ↑Robust.memberRobustN) $$ Hl1 Hb with Hb
    icases Hb with ⟨%γm, Hk⟩
    imod Hclose $$ [Htkh] with -
    · inext; iright; iright; iframe Hcr Htkh
    ihave Hlc : £ Robust.crashCredits $$ [Hlc Hl4]
    · iapply (lc_split (n := 1) (m := 4)).2; iframe
    imod (hCR ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ V' γm rfl rfl) $$
      Hk Hlc Hcr Hrest Hic Hosi with ⟨%γm', %ds', Hd', Hp'⟩
    imodintro
    iunfold Robust.memberPcRD
    isplitl [Hd' Hp' Hgs']
    · iunfold Robust.memberPcR
      isplitl [Hd' Hp']
      · iunfold Robust.memberGenR
        isplitr
        · iexact Hcf
        iexists γm', ds'
        isplitl [Hd']
        · iexact Hd'
        iexact Hp'
      · iexact Hgs'
    · iexact Hdf
  · -- the handler's own token: impossible
    icases Htk2 with ⟨-, Htk2⟩
    imod Htk2 with Htk2
    iexfalso
    iapply token_exclusive (GF := etcdDistGF) γh $$ Htkh Htk2

set_option maxHeartbeats 1600000 in
/-- **The cluster's start with crashing boot-only members, over the interface** (`clusterStartDCC_R` for `bootOnlyProg`, without `hServe`; `clusterStartDCC` with `hboot`, `hcrash`,
`hNSF`, `hNSC`, `wp_MarshalBoot`, `hBK`, `hCrashC`, `hFirst` and the backend keeps replaced by each member's interface
laws `hLaws`): the same start, each member's generations from `memberPcRD (I c i)`. -/
theorem clusterStartBootOnly_R [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (Hdisc : d.discovery = []) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (Hfips : crypto.fips140.GodebugFips140Off)
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (Hrb : receiptBound etcdDistGF ≤ etcdSteps)
    (I : ClusterNames → Nat → Robust.MemberDiskI etcdDistGF)
    (hLaws : ∀ (c : ClusterNames) (i : Nat), Robust.MemberDiskI.StartOk c d boot →
      Robust.MemberDiskI.LawsB0 (I c i) c d boot i) (hhost : netutil.GetDefaultHost.law) :
    letI := etcdNetExtsCrashInterpD4b; (⊢ regCtx -∗ ([∗list] a ∈ d.members.flatMap Member.addrs, addrUnset a) ={⊤}=∗
      ∃ c : ClusterNames, ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = .none ∧ c.γk.cret = cretOf d ∧ c.NamesInj⌝ ∗
        clusterFactsOf (GF := etcdDistGF) c false ∗
        etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0))) ∗
        clientSvcFacts (cmsD d) (c.view false) ∗
        ([∗list] id ∈ d.ids, lease.lessorSlot (GF := etcdDistGF) (c.ls id)) ∗
        ⌜∀ (i : Nat) (m : Member) (env : GoString → GoString), d.members[i]? = some m →
          env go!"ETCD_VERIFY" = go!"" → env go!"GRPC_BINARY_LOG_FILTER" = go!"" →
          Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
            (bootOnlyProg d i) env (Robust.memberPcRD (GF := etcdDistGF) (I c i) c d boot i)⌝ ∗
        [∗list] i ↦ m ∈ d.members, ∀ (L : GooseLocalGS etcdDistGF) (σ : state),
          ⌜L.goose_go_local_context = lctx⌝ -∗
          ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
          ⌜ServerStart m σ⌝ -∗
          Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
          ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Robust.memberPcRD (GF := etcdDistGF) (I c i) c d boot i L) := by
  obtain ⟨ha, hlm, hcmp⟩ := Hcls
  have hne : d.members ≠ [] := Hd.members.1
  have hcs := clusterStartDC (GF := etcdDistGF) d Hd boot Hbf (by unfold etcdSteps at Hrb; omega) .none
    (nomatch ·) (cretOf d) (cretOf_bootCfg Hd) (cretOf_auth Hd)
  iintro #Hreg Hs
  imod hcs $$ Hreg Hs with ⟨%c, %Hc, #Hcf, Hetcd, -, #Hcs, #Hsl, Hms⟩
  -- Keep the address in Hms indexed by the deployment for the first-generation law.
  isimp only [ha] at Hcf
  isimp only [ha, Bool.false_eq_true, ↓reduceIte] at Hetcd
  isimp only [ha] at Hcs
  ihave Hms := memberShares_ok c .none d (distPs d) (distCtxs d) boot d.members $$ Hms
  icases Hms with ⟨Hms, %Hok⟩
  obtain ⟨cret', Hok⟩ := Hok hne
  rw [ha] at Hok
  obtain ⟨hlog, hlmc, hcret, hinj⟩ := Hc
  have Hcok : memberClOk (memberClD c d boot) := by
    simp only [memberClOk, memberClD, memberClOf]
    exact ⟨Hok.2.2.2.2.2.2.1, Hok.2.2.2.2.2.2.2.1, Hok.2.2.2.2.2.2.2.2.1, Hok.2.2.2.2.2.2.2.2.2.1,
      Hok.2.2.2.1, Hok.2.2.2.2.1, hlog, Hok.1, Hok.2.2.2.2.2.2.2.2.2.2.2.1,
      Hok.2.2.2.2.2.2.2.2.2.2.2.2.1, Hok.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      Hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have Hγb : c.γ.boot = LogEntry.toEntries boot 0 ∧ c.γ.rule = srvRule (W64 0) c.γ.boot :=
    ⟨Hok.2.2.1, by rw [Hok.2.2.1]; exact Hok.2.1⟩
  imodintro
  iexists c
  isplitr
  · ipureintro; exact ⟨hlog, hlmc, hcret, hinj⟩
  isplitr
  · iexact Hcf
  isplitl [Hetcd]
  · iexact Hetcd
  isplitr
  · iexact Hcs
  isplitr
  · iexact Hsl
  isplitr
  · ipureintro
    intro i m env hm hE hB
    exact MainBootOnly.wp_proofR d Hd Hdisc ⟨ha, hlm, hcmp⟩ boot Hbf Henv env hE hB Hfips c i m hm Hcok (I c i)
      (hLaws c i ⟨Hcok, Hγb, Hbf⟩) hhost
  iapply (BigSepL.bigSepL_mono (fun {i m} hm => ?_)) $$ Hms
  iintro Hsh %L %σ %hL %hth %hS Hfs Hgs
  iapply ((hLaws c i ⟨Hcok, Hγb, Hbf⟩).first L m σ hL hm hS) $$ Hsh Hfs Hgs

set_option maxHeartbeats 1600000 in
/-- **The boot-only start, over the interface** (`etcdBootCOff_R`'s, for `bootServers` and no stable machine): for
every family `I` of member-disk interfaces whose laws hold (`hLaws`), the start update from the deployment's addresses
unset to each member's generations' precondition `memberPcRD (I π c i)`, with each member's boot-only program
safe in every generation and its first generation's precondition from its file start. No `Serve` hypothesis: the
program stops at `NewServer`. -/
theorem etcdBootOnly_R [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (Hdisc : d.discovery = []) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d) (σs : List state)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) (hhost : netutil.GetDefaultHost.law) :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
    ∀ (I : NetProtoGS → ClusterNames → Nat → Robust.MemberDiskI etcdDistGF),
    (∀ [π : NetProtoGS] (c : ClusterNames) (i : Nat), Robust.MemberDiskI.StartOk c d boot →
      Robust.MemberDiskI.LawsB0 (I π c i) c d boot i) →
      ⊢ ([∗list] a ∈ d.addrs, Net.addrUnset a) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF) (Ps : Nat → IProp etcdDistGF),
          ⌜∀ (i : Nat) (m : Expr × state), (bootServers d σs)[i]? = some m →
            Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
              m.1 (extLocal Fs.fsExt m.2.world).env (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), ([] : List (Expr × state))[j]? = some m →
            Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ bootServers d σs, ∀ L : GooseLocalGS etcdDistGF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
            Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ ([] : List (Expr × state)), Ps j := by
  intro G hb I hLaws
  obtain ⟨ha, hlm, hcmp⟩ := Hcls
  iintro Hs
  imod netProto_alloc ⊤ with ⟨%π, #Hreg⟩
  simp only [Deployment.addrs]
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hm, -⟩
  have hcs := clusterStartBootOnly_R d Hd Hdisc ⟨ha, hlm, hcmp⟩ boot Hbf Henv Hfips hb (I π)
    (fun c i => hLaws c i) hhost
  imod hcs $$ Hreg Hm with ⟨%c, %Hc, -, -, -, -, %Hwp, Hfirst⟩
  have hsl : (bootServers d σs).length = d.members.length := by simp [bootServers, Hσs.1]
  -- each member's start state: the member's `ServerStart`
  have hst : ∀ (i : Nat) (m : Expr × state), (bootServers d σs)[i]? = some m →
      ∃ (hi : i < d.members.length), m = (bootOnlyProg d i, σs[i]'(by rw [Hσs.1]; exact hi)) ∧
        ServerStart d.members[i] σs[i] := by
    intro i m hm
    unfold bootServers at hm
    rw [List.getElem?_mapIdx] at hm
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hm
    obtain ⟨hiσ, rfl⟩ := List.getElem?_eq_some_iff.1 hσ
    have hi : i < d.members.length := by rw [← Hσs.1]; exact hiσ
    exact ⟨hi, rfl, Hσs.2 (d.members[i], σs[i]) (List.mem_iff_getElem.mpr
      ⟨i, by simp [List.length_zip]; omega, by simp [List.getElem_zip]⟩)⟩
  imodintro
  iexists (fun i => Robust.memberPcRD (GF := etcdDistGF) (I π c i) c d boot i),
    (fun _ => (iprop(True) : IProp etcdDistGF))
  isplitr
  · ipureintro
    intro i m hm
    obtain ⟨hi, rfl, -⟩ := hst i m hm
    exact Hwp i d.members[i] _ (List.getElem?_eq_getElem hi) (HEnv _ (List.getElem_mem _))
      (Hbinlog _ (List.getElem_mem _))
  isplitr
  · ipureintro
    intro j m hm
    simp at hm
  isplitl [Hfirst]
  · ihave Hfirst := (BigSepL.bigSepL_mono
      (Ψ := fun i _ => iprop(∀ (L : GooseLocalGS etcdDistGF) (σ : state),
        ⌜L.goose_go_local_context = lctx⌝ -∗
        ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
        ⌜∃ (hi : i < d.members.length), ServerStart d.members[i] σ⌝ -∗
        Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
        ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Robust.memberPcRD (GF := etcdDistGF) (I π c i) c d boot i L))
      (fun {i m} hm => by
        iintro H %L %σ %hL %hth %hS Hfs Hgs
        obtain ⟨hi, hS⟩ := hS
        have hm' := List.getElem?_eq_some_iff.1 hm
        obtain ⟨-, rfl⟩ := hm'
        iapply H $$ %L %σ %hL %hth %hS Hfs Hgs)) $$ Hfirst
    ihave Hfirst := cls_bigSepL_idx _ d.members (bootServers d σs) hsl.symm $$ Hfirst
    iapply (BigSepL.bigSepL_mono (fun {i m} hm => ?_)) $$ Hfirst
    iintro H %L %hL %hth Hfs Hgs
    obtain ⟨hi, rfl, hS⟩ := hst i m hm
    iapply H $$ %L %_ %hL %hth %(⟨hi, hS⟩ : ∃ (hi : i < d.members.length), ServerStart d.members[i] _) Hfs Hgs
  · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp etcdDistGF)) (fun _ _ _ => BI.true_intro))
    iempintro

/-- **A member's boot-only program on a deployment the program refuses** (outside `etcd_bootonly_robust`'s proof of
the class): from no package initialized and the main thread's token, under any ghost state over the statement's local
context, `MainBootOnly` checks `deployment.WellFormed` (`wp_WellFormed`: `nil` only for a well-formed deployment) and
then `bootOnlyClass` (`true` only in the class) and returns at the first that fails, before using a file or the
network (as `serverBadWp` for `MainDeployment`). -/
theorem bootOnlyBadWp [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [srv_sem : server.Assumptions]
    (d : Deployment)
    (Hbad : ¬ (d.WellFormed ∧ (d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)))
    (Hfips : crypto.fips140.GodebugFips140Off) (k : Nat)
    [G : GooseGlobalGS .hasLC etcdDistGF] (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (hE : Fs.fsEnv (L := L) go!"GRPC_BINARY_LOG_FILTER" = go!"") (hhost : netutil.GetDefaultHost.law) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
    (⊢ ownGoState (hG := L.goose_go_stateGS) ∅ -∗ threadTok ={⊤}=∗
      WP (bootOnlyProg d k) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }}) := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  try simp only at hL
  subst hL
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lc, nh, gs, th, cr⟩⟩
  iintro Hgs Htok
  imod (prometheus.regKeys_alloc (GF := etcdDistGF) server.regQs server_regQsOk) with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS etcdDistGF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := etcdDistGF) server.regQs $$ Hregs
  ihave Hown := ownInitializing_of_empty (server.getIsPkgInit (GF := etcdDistGF)) $$ Hgs
  imodintro
  unfold bootOnlyProg
  wp_apply (server.wp_initialize' Hfips hE hhost _ server.getIsPkgInit_wf) $$ [Hown Hns] as ⟨-, #Hpkg⟩
  · iframe
  wp_bind (deploymentLit d)
  iapply wp_deploymentLit
  iintro %v #Hrepr
  -- `MainBootOnly(d, k)`
  wp_func_call
  wp_call
  try wp_auto
  wp_apply (wp_WellFormed v d Hfips) $$ [] as %err %Herr
  · iframe #
  cases err with
  | ok ei =>
    -- `deployment.WellFormed(d) != nil`: return
    have hne : interface.ok ei ≠ interface.nil := fun h => by cases h
    repeat' (first
      | (ipureintro; rfl)
      | (wp_if_destruct <;> try (exfalso; exact hne (by simpa using Hif)))
      | wp_auto)
  | nil =>
    have Hd := Herr rfl
    repeat' (first
      | wp_if_destruct
      | wp_auto)
    -- `!bootOnlyClass(d)`: return, since `d` is well formed and so outside the class
    wp_apply (server.bootOnlyClass.wp_proof v d) $$ [] as %bcl %Hbcl
    · iexact Hrepr
    cases bcl
    · simp only [Bool.not_false]
      repeat' (first
        | (ipureintro; rfl)
        | wp_if_destruct
        | wp_auto)
    · exact absurd ⟨Hd, Hbcl rfl⟩ Hbad

end crash

/-! ## Closed over today's slot (`I_slot`, `I_slot_laws`), at theorem A's open laws -/

namespace Robust

section bridge

open Iris.ProgramLogic Robustness Net etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

/-- **Theorem A's open laws but `Serve`** (at today's slot: `hF0e`, `hR`, `hNSF`, `hNSC`,
`hCrashC`, `hBK`, word for word; not `hServe`: the boot-only program serves nothing), at every Go context, deployment
and global ghost state. Today's slot realizes the facade's laws from them (`I_slot_laws`); they are open in theorem A
too, not `sorry`s of this file. (#99 boot9, 2026-12-20) `hNSC` stays at `NewServer.arm.law` (theorem A's is now
`armE`, with `MainLogger`'s `wal.Exist` folded in; `MainBootOnly` runs no `Exist`), and the #99 bundle `hCL` (A's
too) is added; today's slot realizes the boot-only laws from them (`I_slot_lawsB0`). -/
def BootOnlyOpenLaws : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment),
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF],
    (∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat),
      memberCrash.memberFirstCrashF0e.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
        (bkImage.KeepB (G := G)) (bkImage.KeepBc (G := G)) etcdCQ) ∧
    (∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat),
      memberCrash.memberFirstCrashR.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
        (bkImage.KeepB (G := G)) (bkImage.KeepBc (G := G)) etcdCQ) ∧
    (∀ [π : NetProtoGS] (i : Nat) (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF)
        (ctxs : List (List w8)),
      NewServer.arm.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) (bkImage.KeepB (G := G)))
          (memberCrash.memberKbcOf (memberIdD d i) (bkImage.KeepBc (G := G))))
        (.fresh ctxs)) ∧
    (∀ [π : NetProtoGS] (i : Nat) (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF)
        (w : DirImage),
      NewServer.arm.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr
          (memberCrash.memberKbOf (memberIdD d i) (bkImage.KeepB (G := G)))
          (memberCrash.memberKbcOf (memberIdD d i) (bkImage.KeepBc (G := G))))
        (.crashed w)) ∧
    (∀ (L : GooseLocalGS etcdDistGF), ∀ [MemStorReg etcdDistGF],
      bootstrap.specCrashContract (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) ∧
    (∀ [π : NetProtoGS] (L : GooseLocalGS etcdDistGF), ∀ [MemStorReg etcdDistGF],
      bootstrap.firstK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) ∧
    -- (#99 boot9) the #99 premises, bundled (`member_crash_boot`'s): the slot's (4) builds the running monitors' row;
    -- on the #99 branches until `corruptLinks_law_holds` (the landing gate)
    (∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))

set_option maxHeartbeats 1600000 in
/-- **The boot-only start at today's slot**: `etcdBootOnly_R` at `I_slotD` and `I_slot_laws`, from theorem A's open laws but `Serve`. The realization is generic in `etcdBootOnly_R`: today it is
closed by `I_slot_laws`; the component realization (`I_comp`, `I_comp_laws`) is to close it later, in place of this
theorem. -/
theorem etcdBootOnly_viaSlot [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (hL : BootOnlyOpenLaws)
    (d : Deployment) (Hd : d.WellFormed) (Hdisc : d.discovery = []) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d) (σs : List state)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) (hhost : netutil.GetDefaultHost.law) :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
      ⊢ ([∗list] a ∈ d.addrs, Net.addrUnset a) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF) (Ps : Nat → IProp etcdDistGF),
          ⌜∀ (i : Nat) (m : Expr × state), (bootServers d σs)[i]? = some m →
            Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
              m.1 (extLocal Fs.fsExt m.2.world).env (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), ([] : List (Expr × state))[j]? = some m →
            Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ bootServers d σs, ∀ L : GooseLocalGS etcdDistGF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
            Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ ([] : List (Expr × state)), Ps j := by
  intro G hb
  obtain ⟨hF0e, hR, hNSF, hNSC, hCrashC, hBK, hCL⟩ := hL d
  have hrb62 : ReceiptBoundLe etcdDistGF (2 ^ 62) := ⟨by unfold etcdSteps at hb; omega⟩
  have hcrash : ∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat),
      memberGen_crash.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
        (memberCrash.memberKeepS (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
          (memberCrash.memberKeepFOf (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
            (bkImage.KeepB (G := G)) (bkImage.KeepBc (G := G)))
          (bkImage.KeepB (G := G)) (bkImage.KeepBc (G := G)))
        etcdCQ := fun boot c i =>
    have hS := memberCrash.memberFirstCrash_split _ _ _ _ _ etcdCQ
      (memberCrash.memberFirstCrashF_law_holds _ _ _ _ _ etcdCQ (fun _ _ h => h.2) (fun _ _ h => h.1)
        (bkImage.memberBackend_law_KeepB _ _) bkImage.memberBackendF_law_KeepB
        (memberCrash.memberFirstCrashF0_law_holds _ _ _ _ _ etcdCQ (fun _ _ h => h.2) (fun _ _ h => h.1) rfl hrb62
          (hF0e boot c i))
        (memberCrash.memberFirstCrashFTP_law_holds _ _ _ _ etcdCQ (fun _ _ h => h.2) (fun _ _ h => h.1) rfl hrb62
          bkImage.memberBackendF_law_KeepB)) (hR boot c i)
    memberCrash.memberGenS_crash_law_holds _ _ _ _ _ _ etcdCQ (fun _ _ h => h.2) (fun _ _ h => h.1) hS.1 hS.2
      (bkImage.memberBackend_law_KeepB _ _) (bkImage.memberBackend_law_KeepBc _ _)
  exact etcdBootOnly_R d Hd Hdisc Hcls boot Hbf Henv σs Hσs HEnv Hbinlog Hfips hhost hb
    (fun _ c i => I_slotD c d boot i (bkImage.KeepB (G := G)) (bkImage.KeepBc (G := G)))
    (fun c i hok => I_slot_lawsB0 c d boot i _ _ hok Hd Hcls Henv Hfips hb
      (memberFirst_of_share_law_holds Hd Hcls.1 hb c boot i) (hcrash boot c i)
      (fun L => _root_.Perennial.EtcdGrove.proto.wp_MarshalBootConfChange (hG := ⟨G, atCtx L⟩))
      (hNSF i) (hNSC i) (fun L => hBK L) hCrashC hCL)

end bridge

end Robust

/-! ## The statement -/

section top

open Robustness

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdNetExts_hasClock etcdFsSemOk

/-- **`etcd_bootonly_robust`, from theorem A's open laws but `Serve`** (`BootOnlyOpenLaws`): by the crash adequacy
`robust_of_dist_crash_adequacy_etcdNet` at D4b's issue record (`etcdNetExtsStall`, the thread bound `etcdThreads`,
every receipt bound up to `etcdSteps`, no stable machine), then `etcdNetExts_robust_stall` to
`RobustWithAssumption etcdEnvAssumption` over the real extensions; each member's `FsInit` from its `ServerStart`. As
`etcd_safe_of_boot`, by the deployment's case, which `MainBootOnly` checks in Go:
- well formed and of theorem A's class: at its addresses, over `etcdBootOnly_viaSlot`;
- otherwise: at no address, each member's program returning in every generation (`bootOnlyBadWp`,
  `crashBootBad_of_wp`).
Renamed to `TopLevelRobustness.lean` (`theorem etcd_bootonly_robust`) once its hypothesis is discharged
(`SCAFFOLD.md`). -/
theorem etcd_bootonly_robust_of_laws (hL : Robust.BootOnlyOpenLaws) (hhost : netutil.GetDefaultHost.law)
    -- open (2026-12-28): the deployments with a discovery service, whose members boot with no such service running
    (hdisc : etcd_bootonly_robust.specWhere (fun d => d.discovery ≠ [])) :
    etcd_bootonly_robust.spec := by
  refine etcd_bootonly_robust_of_cases ?_ hdisc
  intro _ _ _ _ _ d Hdisc boot Hbf Henv σs g Hσs HEnv Hbinlog Hfips
  refine etcdNetExts_robust_stall ?_
  have Hfs : ∀ m, m ∈ bootServers d σs ++ ([] : List (Expr × state)) →
      Fs.FsInit (extLocal Fs.fsExt m.2.world) := by
    intro m hm
    simp only [List.append_nil, bootServers, List.mem_mapIdx] at hm
    obtain ⟨i, hi, rfl⟩ := hm
    have hi' : i < d.members.length := Hσs.1 ▸ hi
    exact (Hσs.2 (d.members[i], σs[i]) (List.mem_iff_getElem.mpr
      ⟨i, by simp [List.length_zip]; omega, by simp [List.getElem_zip]⟩)).1
  by_cases Hgood : d.WellFormed ∧ (d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
  · exact robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcdDistGF) d.addrs
      (bootServers d σs) [] g etcdThreads etcdSteps 0 (Nat.zero_le _) Hgood.1.addrs.1 Hgood.1.addrs.2 Hfs
      (fun _ hb => Robust.etcdBootOnly_viaSlot hL d Hgood.1 Hdisc Hgood.2 boot Hbf Henv σs Hσs HEnv Hbinlog Hfips hhost hb)
  · refine robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcdDistGF) []
      (bootServers d σs) [] g etcdThreads etcdSteps 0 (Nat.zero_le _) List.nodup_nil (by simp) Hfs
      (fun _ hb => ?_)
    iintro -
    imodintro
    iexists (fun _ (L : GooseLocalGS etcdDistGF) => ownGoState (hG := L.goose_go_stateGS) ∅),
      (fun _ => (iprop(True) : IProp etcdDistGF))
    isplitr
    · ipureintro
      intro i m hm
      simp only [bootServers, List.getElem?_mapIdx] at hm
      obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hm
      have hbl := Hbinlog σ (List.mem_of_getElem? hσ)
      exact crashBootBad_of_wp _ _
        (fun L hL hE => bootOnlyBadWp d Hgood Hfips i L hL ((congrFun hE _).trans hbl) hhost)
    isplitr
    · ipureintro
      intro j m hm
      simp at hm
    isplitl
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp etcdDistGF)) (fun _ _ _ => by
        iintro - %L %_ %_ - Hgs
        imodintro
        iexact Hgs))
      iempintro
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp etcdDistGF)) (fun _ _ _ => BI.true_intro))
      iempintro

end top

end etcd_dist
end EtcdGrove
end Perennial

end

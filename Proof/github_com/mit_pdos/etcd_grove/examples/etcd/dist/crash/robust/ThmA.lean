/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M0; branch `robust-scaffold-thma/2026-12-09`, not for landing).** Theorem A restated over the
member-disk interface (`Facade.lean`, `NewServerFacade.lean`), the plausibility test of #92's facade: A's body proved,
with no `sorry`, from the interface's laws (1)-(5) for every member and the canonical dist `Serve` alone. None of
today's slot, custody or directory-state names appears in these statements: the keep slot (`srvKeepInv`), its keys and
witnesses (`SrvKeepKey`, `SrvKN`), the custody (`SrvCustody.gen`), the directory (`srvMemberDir`, `DirState`), the backend
keeps (`KeepB`/`KeepBc`), the first start's leftovers (`memberFirstL`) and the restart image (`memberRestart`).
- `member_crash_boot_R`: `member_crash_boot` (`MemberCrashBoot.lean`) over the interface. The generation slot
  (`memberGenSlotR`) holds `memberGenR` until `NewServer`'s step, where (2) `boot` turns its disk and protocol state
  into `code ∗ keep` and the slot closes at its booted arm with `keep`; `NewServer` is (4); the crash handler takes (3)
  from the booted arm, or (5) from the unbooted one.
- `clusterStartDCC_R`: `clusterStartDCC` over it ((1) for the first generation).
- `etcdBootCOff_R`: theorem A (`etcdBootCOff_holds`) with `hF0e`, `hR`, `hNSF`, `hNSC`, `hBK` and `hCrashC` (and the
  backend keeps) replaced by the interface's laws, at any interface family `I`; its members' `Pc` is `memberPcRD`.
`hCrashC` (`bootstrap.specCrashContract`) and `wp_MarshalBoot` are gone from these statements: they were used only to
build `NewServer`'s precondition (the restart's `bootContract`, the boot log's `bootMarshal` for the boot law), which (2)
and (4)'s realization now does. Listed in `etc/tier-linking.txt` (it applies the linking module `clusterStartDC`'s
start and `MainLogger.wp_proofRunB` with linked callees, as `MemberCrashBoot`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.featureGate
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.featureGate__OverrideDefault
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.NewServerFacade
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.MemberArms
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.HostLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.HashKVMemberSrc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.ClusterStartCC
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendKeep
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberFirstF0
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberFirstFT
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberBootHolds
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberFirstShare
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.Start
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AdequacyClient
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartLentLinked

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.StableAuthLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseBootFloor
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.HealthFloor
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLoggerRunAt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDiscoveryRun
public import Net.Proof.net.Listener__Close
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseBootCfgLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MetricsRightsLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

open authon

section global
variable [G : GooseGlobalGS HasLC.hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The initial allocation supplies the stable names once. Keep them outside
the disk interface, since each restart chooses its own store names. -/
def Robust.memberPcViewAt [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] [π : NetProtoGS] (I : Robust.MemberDiskI GF) (c : ClusterNames)
    (d : Deployment) (boot : List LogEntry) (i : Nat)
    -- (#102 item 9) the name of the member's KV floor, `none` if it keeps none
    (g : Option GName) (Addr : IProp GF)
    (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtx L⟩
  iprop(authExpiryCap d.cfg.auth c.γk ∗ discAt (GF := GF) d ∗ Robust.memberPcRD I c d boot i L Addr ∗ memberAuthRest d.cfg.auth (c.view d.cfg.auth) (memberIdD d i) ∗
    memberLeaseRest (c.view d.cfg.auth) (memberIdD d i) ∗ memberKvRest g (c.view d.cfg.auth) ∗
    spenderRest ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)))

abbrev Robust.memberPcView [GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [π : NetProtoGS] (I : Robust.MemberDiskI GF) (c : ClusterNames)
    (d : Deployment) (boot : List LogEntry) (i : Nat) :=
  Robust.memberPcViewAt I c d boot i none
    (memberAddrD c d i)

end global

/-- The server side of the selected protocol after readiness. Its store
is the current generation's. The client address still has the original view. -/
abbrev Serve_dist.specAtMode (au : Bool) (lm : lease.Mode) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    [π : NetProtoGS] (s : Loc) (a : GoString) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (mid : w64) (Γ : DistView) (γl : GName) (K wt : Bool),
  Γ.auth = au → Γ.kv.lm = lm → leasePeersOk →
  (Γ.auth = true → ∀ a b, Γ.au a = Γ.au b → a = b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      zapLoggerOk lg ∗
      ⌜v3rpc.ServerMethodSets ∧ grpcRepliesFit ∧ srvLevels (GF := GF) ∧
        server.kvServeCongr au ρ Γ⌝ ∗
      server.memberUpAt au K s ρ E₀ lg γn mid Γ.kv.lm γl true [] (serveLink au none Γ mid) (wt := wt) ∗
      kvWlIsM Γ.auth Γ.kv none ∗
      etcdAddrAtW (Gg := hG.goose_globalGS) a Γ none mid }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve)) (Val #s))
      (Val #a))
  {{ (err : GoInterface), RET #err; True }}

/-- The address and optional capability belong to the same member. Each new
generation supplies its own server and registry for the same cluster. -/
abbrev Serve_dist.specAtMember [π : NetProtoGS] (c : ClusterNames) (au : Bool) (lm : lease.Mode)
    (a : GoString) (mid : w64) (g : Option GName) (Addr : IProp GF)
    (df : Option (Loc → apply.AEnv GF → IProp GF)) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)]
    (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (γl : GName) (wt : Bool), (c.view au).kv.lm = lm → leasePeersOk →
  (au = true → ∀ a b, (c.view au).au a = (c.view au).au b → a = b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      zapLoggerOk lg ∗
      ⌜v3rpc.ServerMethodSets ∧ grpcRepliesFit ∧ srvLevels (GF := GF) ∧
        Robust.serveCongrAt c au df.isSome ρ⌝ ∗
      server.memberUpAt au true s ρ E₀ lg γn mid (c.view au).kv.lm γl true [] (serveLink au g (c.view au) mid) df
        (server.needPub (c.view au).kv.lm g) wt ∗
      kvWlIsM au (c.view au).kv none ∗ Addr }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve)) (Val #s))
      (Val #a))
  {{ (err : GoInterface), RET #err; True }}

/-- A member that serves at the address facts `Addr'` serves at stronger ones. -/
theorem Serve_dist.specAtMember_mono [π : NetProtoGS] {c : ClusterNames} {au : Bool} {lm : lease.Mode}
    {a : GoString} {mid : w64} {g : Option GName} {Addr Addr' : IProp GF}
    {df : Option (Loc → apply.AEnv GF → IProp GF)} (hA : Addr ⊢ Addr')
    (h : Serve_dist.specAtMember (GF := GF) (hG := hG) c au lm a mid g Addr' df) :
    Serve_dist.specAtMember (GF := GF) (hG := hG) c au lm a mid g Addr df := by
  intro _ _ s ρ E₀ lg γn γl wt hlm hlp hi
  have Hw := h s ρ E₀ lg γn γl wt hlm hlp hi
  iintro %Φ ⟨H1, H2, H3, H4, H5, Ha⟩ HΦ
  iapply Hw $$ [H1 H2 H3 H4 H5 Ha] HΦ
  iframe H1 H2 H3 H4 H5
  iapply hA $$ Ha

abbrev Serve_dist.specAtNone (au : Bool) := Serve_dist.specAtMode (GF := GF) (hG := hG) au .none

theorem Serve_dist.offNone_of_canon (h : Serve_dist.specCanonOffNone (GF := GF) (hG := hG)) :
    Serve_dist.specAtNone (GF := GF) (hG := hG) false := by
  intro _ _ π s a ρ E₀ lg γn mid Γ γl K wt hau hlm hlp _
  have hw := h s a ρ E₀ lg γn mid Γ γl hau hlm hlp
  rw [hlm] at hw ⊢
  iintro %Φ ⟨H1, H2, H3, Hm, H5⟩ HΦ
  iapply hw $$ [H1 H2 H3 Hm H5] HΦ
  iframe H1 H2 H5
  isplitl [H3]
  · iExactEq H3; rfl
  iapply (server.memberUpL_of_At K s ρ E₀ lg γn mid γl true wt [] (serveLink false none Γ mid)) $$ Hm

end

section crash

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdFsSemOk

/-- Keep the member configuration of the disk laws and take the client plan
from the deployment actually checked at startup. The Auth flag describes
what clients run. ConfigOf copies it, but memberCfg ignores it. -/
def Deployment.withClientPlan (d input : Deployment) : Deployment :=
  { d with
    cfg := { d.cfg with auth := input.cfg.auth }
    workloads := input.workloads
    nodes := input.nodes }

/-- **A member's boot program**: `server`'s initialization, then a function `fn` that, at the literal of some deployment `D`, makes
member `i`'s `MainDeploymentLogger` call at `actual`, whatever resources `R` the call takes. `MainDeployment` is one, at `D := actual`
(`memberProgOk_server`), and `MainDiscovery`, whose `actual` is `D`'s discovery service (`memberProgOk_discovery`): what the crash boot
needs of the program, for both clusters of a deployment with a discovery service. -/
def MemberProgOk [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] (actual : Deployment) (i : Nat) (prog : Expr) : Prop :=
  ∃ (D : Deployment) (fn : val),
    prog = (github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.initialize' #() ;;
      App (App (Val fn) (deploymentLit D)) (Val #(W64 i))) ∧
    ∀ L : GooseLocalGS etcdDistGF, letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ (R : IProp etcdDistGF) (g : GoString → IProp etcdDistGF) (σ0 : GMap GoString Bool)
        (v : github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Deployment),
      L.goose_go_local_context = lctx →
      (∀ (lg : Loc) (v' : github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Deployment),
        {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
            zapLoggerOk lg ∗ threadTok ∗ deploymentRepr (GF := etcdDistGF) v' actual ∗ ownInitLb g σ0 ∗ R }}
          (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDeploymentLogger))
            (Val #v')) (Val #(W64 i))) (Val #lg))
        {{ RET #(); True }}) →
      {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
          threadTok ∗ deploymentRepr (GF := etcdDistGF) v D ∗ ownInitLb g σ0 ∗ R }}
        (App (App (Val fn) (Val #v)) (Val #(W64 i)))
      {{ RET #(); True }}

section progs
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

set_option maxHeartbeats 6400000 in
/-- A member's own program. -/
theorem memberProgOk_server (d : Deployment) (i : Nat) : MemberProgOk (G := G) d i (serverProg d i) := by
  refine ⟨d, _, rfl, fun L R g σ0 v hL h => ?_⟩
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩
  exact etcd_dist.server.MainDeployment.wp_proofRunR zap.NewNop.wp_proof R g σ0 v d i (fun lg => h lg v)

set_option maxHeartbeats 6400000 in
/-- The discovery service's member's program: a member of the discovery service's cluster. -/
theorem memberProgOk_discovery (Hfips : crypto.fips140.GodebugFips140Off) (d : Deployment) (i : Nat) :
    MemberProgOk (G := G) d.discoveryService i (discoveryProg d i) := by
  refine ⟨d, _, rfl, fun L R g σ0 v hL h => ?_⟩
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩
  exact etcd_dist.server.MainDiscovery.wp_proofRunR zap.NewNop.wp_proof R g σ0 v d i (fun lg =>
    etcd_dist.server.MainDiscoveryLogger.wp_proofRunR wp_WellFormed Deployment.DiscoveryService.wp_proof R g σ0 v d i lg Hfips
      (fun v' _ => h lg v'))

end progs

set_option maxHeartbeats 6400000 in
/-- **P4 over the interface**: member `i`'s boot program is safe in every generation from `memberPcRD`, over the
interface `I`'s laws for the member (`hLaws`) and the canonical dist `Serve` (`hServe`). As `member_crash_boot`, with
the keep slot, the custody and `hNSF`/`hNSC`/`hBK`/`hCrashC`/`wp_MarshalBoot` replaced by the laws. -/
theorem member_crash_boot_R_any_prog [HasExt reflectExt] [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    (input d : Deployment) (Hd : d.WellFormed) {lm : lease.Mode} {wt : Bool}
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d) (env : GoString → GoString)
    (HEnv : env go!"ETCD_VERIFY" = go!"") (Hbl : env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (c : ClusterNames) (i : Nat) (m : Member) (hm : d.members[i]? = some m)
    (Hcok : memberClOk (memberClD c d boot) d.cfg.auth lm) (hinj : c.NamesInj)
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : Robust.MemberDiskI etcdDistGF) (g : Option GName) (Addr : IProp etcdDistGF) [Persistent Addr]
    (hHA : Addr ⊢ healthAddrAt (d.cfg.auth || m.mayStop) m.health g c.γk)
    (df : Option (GooseLocalGS etcdDistGF → Loc → apply.AEnv etcdDistGF → IProp etcdDistGF))
    (hLaws : Robust.MemberDiskI.Laws I c d boot i d.cfg.auth lm Addr df (server.needPub lm g) (wt := wt)
      (stop := m.mayStop))
    -- (#102 item 6, 2026-12-24) a member whose program may stop it keeps its stop right: its start is lent (`wt = false`)
    (hw : m.mayStop = true → wt = false)
    (hServe : ∀ L : GooseLocalGS etcdDistGF, Serve_dist.specAtMember (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
      c d.cfg.auth lm m.client (memberIdD d i) g Addr (df.map (· L)))
    -- (#99 boot9, as `member_crash_boot`) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds`
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    -- (mainarm, 2026-12-28) `embed`'s `init()`, which `dist.server`'s initializer runs since it imports `etcdmain`
    (hhost : netutil.GetDefaultHost.law)
    -- (mainarm) the program's other arm, etcd's own main (`server.EtcdMain`), over the interface (`EtcdMainArm.lean`)
    (hEM : Robust.MemberArms I c d (d.withClientPlan input) boot i g Addr)
    (prog : Expr) (hprog : MemberProgOk (G := G) (d.withClientPlan input) i prog) :
    letI := etcdNetExtsCrashInterpD4b
    Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps prog
      env (Robust.memberPcViewAt (GF := etcdDistGF) I c d boot i g Addr) := by
  -- the laws taken out before the generations' contexts are in scope (a context variable is a local instance)
  have hRC := hLaws.restCrash
  have hCR := hLaws.crash
  have hSt := hLaws.start
  have hEMcr := hEM.crash
  have hDs := hEM.disc
  intro L hL hE h1 h2 h3
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩
  -- (env80, lean's pin) `ETCD_VERIFY` off in this generation's process, from its environment `env`
  have HEnvOff : EtcdVerifyOff (GF := etcdDistGF) := etcdVerifyOff_of_env ((congrFun hE _).trans HEnv)
  iintro HP Htok
  iunfold Robust.memberPcViewAt at HP
  icases HP with ⟨#Hcap, #Hdisc, HP, Hauth, Hlease, Hkvf, Hsp⟩
  imod memberBoth_alloc d.cfg.auth g (c.view d.cfg.auth) (memberIdD d i) $$ [$Hauth $Hlease $Hkvf] with
    ⟨%high, #Hhigh, Hstart, Hstop, HstopL, HstopK⟩
  iunfold Robust.memberPcRD at HP
  icases HP with ⟨Hpc, #Hdf⟩
  iunfold Robust.memberPcR at Hpc
  icases Hpc with ⟨Hg, Hgs⟩
  -- the cluster's facts copied out of `memberGenR` (persistent), for the crash handler
  iunfold Robust.memberGenR at Hg
  icases Hg with ⟨#Hcf, Hg⟩
  ihave #Hkv : kvInv (GF := etcdDistGF) ⟨c.γ, [], W64 0⟩ c.γk $$ []
  · ihave #Hcf0 := Hcf
    iunfold etcdstart.clusterFacts at Hcf0
    icases Hcf0 with ⟨-, -, -, -, -, #Hkv, -⟩
    iExactEq Hkv; rfl
  imod spenderRest_open ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)) $$ [$Hkv $Hsp] with ⟨HrunS, HstopS⟩
  -- the generation slot over the interface, its token `γh` to the crash handler, the run's token `γb`
  imod token_alloc (GF := etcdDistGF) with ⟨%γh, Htkh⟩
  imod token_alloc (GF := etcdDistGF) with ⟨%γb, Htkb⟩
  imod inv_alloc Robust.memberRobustN ⊤ (iprop(Robust.memberGenR I (memberClD c d boot) ⟨fl, lctx, nh, gs, th, cr⟩ ∨
    (£ Robust.crashCredits ∗ token (GF := etcdDistGF) γb ∗ ∃ γm : GName, I.keep γm ⟨fl, lctx, nh, gs, th, cr⟩) ∨
    (crashed (hC := cr) ∗ token (GF := etcdDistGF) γh) ∨
    (£ 1 ∗ token (GF := etcdDistGF) γb ∗ ∃ w : hEM.W, hEM.keep ⟨fl, lctx, nh, gs, th, cr⟩ w))) $$ [Hg] with #Hslot
  · inext; ileft; iunfold Robust.memberGenR; iframe Hcf Hg
  imodintro
  isplitl [Htok Hgs Htkb Hstart HrunS]
  · -- the run: the generation slot holds `memberGenR`; the `NewServer` step opens it, runs (2) and closes it at
    -- the booted arm
    -- (P4-17) the package's registration rights, its initialization, the deployment's literal, then
    -- `MainDeployment.wp_proofRunR` → `MainDeploymentLogger.wp_proofRunR`, then `MainLogger`'s call `hML`
    -- (mainarm) the package's initializer, which runs `etcdmain`'s, from the empty package state, at the registry name the proof chooses:
    -- the package state at a table that says that none of `grpcFixers` is initialized, and promhttp's rights (`Skel.Stage1.initsGive_of_inits`)
    obtain ⟨D, fn, rfl, hrun⟩ := hprog
    wp_apply (Skel.Stage1.initsGive_of_inits ⟨fl, lctx, nh, gs, th, cr⟩ Hfips ((congrFun hE _).trans Hbl) hhost) $$ Hgs
      as %ig ⟨Hown, #Hpkg, -, Hmet⟩
    -- (mainarm) the package state kept: `MainLogger`'s arm ends the start itself (`startOver`), etcd's main still writes package
    -- variables
    ihave Hown := (ownInitializing_lb (pkgInitOff grpcFixers ig)) $$ Hown
    let actual := d.withClientPlan input
    wp_bind (deploymentLit D)
    -- (P4-21, B4R-10) the literal's six later credits, for the generation slot's opening at `NewServer`
    iapply wp_deploymentLit_lc10
    iintro %v #Hrepr Hlc4
    -- what `MainLogger`'s run takes of the generation: its address facts, the cluster's facts, the generation slot
    let Rg : IProp etcdDistGF := iprop(memberDistFacts (GF := etcdDistGF) c d boot i Addr ∗
      memberCrash.memberClusterFacts (GF := etcdDistGF) (memberClD c d boot) ∗
      Robust.memberGenSlotM hEM.toEtcdMainArm γh γb ⟨fl, lctx, nh, gs, th, cr⟩ ∗
      token (GF := etcdDistGF) γb ∗ £ 10 ∗ startBoth d.cfg.auth g (c.view d.cfg.auth) (memberIdD d i) high ∗
      spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)) ∗
      monoListLbOwn (c.view d.cfg.auth).kv.rlog high ∗ authExpiryCap d.cfg.auth c.γk ∗ embed.metricsRights (hG := hG))
    have hML : ∀ (lg : Loc) (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config), actual.WellFormed →
        {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
            zapLoggerOk lg ∗ threadTok ∗ configRepr cv actual i ∗ startOver ∗ Rg }}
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
      -- the lease mode pinned by the cluster
      have Hlm : (c.view d.cfg.auth).kv.lm = lm := Hcok.2.2.2.2.2.2.2.2.1
      wp_start_folded as ⟨#Hzlg, Htok, #Hcfg, #Hover, HRg⟩
      -- The Go configuration carries the caller's Auth flag. The same
      -- cluster slice represents the disk law's configuration, and both
      -- compute definitionally equal input to NewServer.
      let core := { cv with Auth' := d.cfg.auth }
      ihave #Hcore : configRepr core d i $$ []
      · iunfold configRepr at Hcfg
        icases Hcfg with ⟨%m₀, %h, #Hcl⟩
        iunfold configRepr
        iexists m₀
        isplitr
        · ipureintro
          refine ⟨h.1, ?_⟩
          unfold core
          rw [h.2]
          rfl
        iExactEq Hcl; rfl
      iunfold Rg at HRg
      icases HRg with ⟨#Hdf, #Hcf', Hslot', Htkb, Hlc4, Hstart, HrunS, #Hhigh, #HexpCap, -⟩
      -- (FIT (A) step 2) the cluster's workload pin, out of its facts
      ihave #HpinV : kvWlIs (GF := etcdDistGF) (c.view d.cfg.auth).kv none $$ []
      · rw [show (c.view d.cfg.auth).kv = (memberClD c d boot).γk from rfl, ← kvWlIsM_false]
        iunfold memberCrash.memberClusterFacts at Hcf'
        iapply (etcdstart.clusterFacts_pin (memberClD c d boot).γ (memberClD c d boot).γk
          (memberClD c d boot).issued (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs
          (memberClD c d boot).gen false)
        iexact Hcf'
      ihave %hla : ⌜(memberClD c d boot).γ.lans = true⌝ $$ []
      · iunfold memberCrash.memberClusterFacts at Hcf'
        iapply (etcdstart.clusterFacts_lans (memberClD c d boot).γ (memberClD c d boot).γk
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
      -- (2026-12-28) the members' lease answers, the cluster's
      have Hlans : c.γ.lans = true := hla
      ihave #Hown : http.httpProtoAtG (Gg := hG.goose_globalGS) m.peer (raftProto (netRh γn)) $$ []
      · rw [hγn]
        iapply (peerFactAt c.net c.γ c.γk d (memberIdD d i) m.peer Hdir)
        iexact Hpaf
      -- the `Serve` step from `Serve_dist.specCanonOffNone` (`specCanon`'s instance) at `K = true` and every lessor name `γl` (P4-33: the
      -- `NewServer` step chooses it: fresh at a first start, the recovered lessor's at a restart)
      let dfL := df.map (· (⟨fl, lctx, nh, gs, th, cr⟩ : GooseLocalGS etcdDistGF))
      let chk := Robust.serveMemberAt c d.cfg.auth df.isSome
      have hServeC : ∀ γl : GName, True → server.MainLogger.serveAt (GF := etcdDistGF) (hG := hG) d.cfg.auth true γl lg m
          (memberIdD d i) lm (c.view d.cfg.auth) high
          (startClaimed d.cfg.auth g (c.view d.cfg.auth) (memberIdD d i) high) dfL (server.needPub lm g) Addr chk (wt := wt) := by
        intro γl _ s ρ' E₀' γn' Hcg''
        have Hcg' := Hcg''.1
        have hc' := Robust.serveCongrAt.basic Hcg'
        wp_start_folded as ⟨#Hz, Hup, Hstart, #Hpin, #Ha⟩
        iapply (wp_notCrashed_acc _ _ rfl)
        iintro Hnc
        imod memberUpAt_ready d.cfg.auth true s ρ' E₀' lg γn' (memberIdD d i) lm γl g (c.view d.cfg.auth) high hc'.basic Hlm dfL wt
            $$ [Hup Hstart Hnc] with ⟨Hnc, Hup⟩
        · iframe Hup Hstart Hnc
        imodintro; iframe Hnc
        wp_apply ((hServe ⟨fl, lctx, nh, gs, th, cr⟩) s ρ' E₀' lg γn' γl wt
            Hlm Henv.leasePeers (fun _ => hinj.2)) $$ [Hup] as %serr -
        · isplitr
          · iexact Hz
          isplitr
          · ipureintro; refine ⟨inferInstance, Henv.repliesFit, HLv, ?_⟩
            simpa only [Option.isSome_map] using Hcg'
          isplitl [Hup]
          · rw [Hlm]
            iexact Hup
          isplitr
          · iapply kvWlIsM_none; iexact Hpin
          iexact Ha
        iapply HΦ; itrivial
      -- what (4) takes of the start: the package's initialization, the address facts (whole), the cluster's facts
      ihave #Hpk : isPkgInit (PROP := IProp etcdDistGF)
          pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server $$ []
      · iPkgInit
      ihave #Hdf2 : memberDistFacts (GF := etcdDistGF) c d boot i Addr $$ []
      · iunfold memberDistFacts
        isplitr
        · iexact Hpaf
        isplitr
        · iexact Hat
        iexact Hnbg
      ihave #Hcfe : etcdstart.clusterFacts (GF := etcdDistGF) (memberClD c d boot).γ (memberClD c d boot).γk
          (memberClD c d boot).issued (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs
          (memberClD c d boot).gen $$ []
      · iunfold memberCrash.memberClusterFacts at Hcf'
        iexact Hcf'
      -- the `NewServer` step: at the step, with `notCrashed`, open the generation slot; the booted arm is excluded by
      -- the run's token `γb`, the crashed arm by `notCrashed`; the unbooted arm's later stripped by a credit, then (2)
      -- `boot` at `⊤ \ memberRobustN`, the slot closed at its booted arm with the keep, then (4) `newServer`
      -- (batch 3, L8) the step's row: the interface's built row (6) `start` consumes, at the names the slot held
      let Bt : GName × Perennial.EtcdGrove.Robust.MemberDur → Loc → ReqNames → apply.AEnv etcdDistGF → GName → IProp etcdDistGF :=
        fun x srv ρ E₀ γl => iprop(I.built x.1 ⟨fl, lctx, nh, gs, th, cr⟩ x.2 srv ρ E₀ lg γn (memberIdD d i) lm γl ∗
          monoListLbOwn ρ.kv.rlog high ∗ authExpiryCap d.cfg.auth ρ.kv)
      ihave HNS : server.MainLogger.nsStepB (GF := etcdDistGF) (hG := hG)
          (fun srv ρ E₀ γl => iprop(∃ x, Bt x srv ρ E₀ γl)) (fun _ => True) cv lg
          (d.members.map peerOf) (c.view d.cfg.auth) d.cfg.auth chk $$ [Hslot' Htkb Hlc4 HrunS]
      · iunfold server.MainLogger.nsStepB
        iintro %cfg %cluster %M %pu %cu %fgp %bch %Φe Hpre HΦe
        iapply (wp_notCrashed_acc _ _ rfl)
        iintro Hnc
        iunfold Robust.memberGenSlotM at Hslot'
        iinv Hslot' with Hs Hclose
        all_goals try exact (show (↑Robust.memberRobustN : CoPset) ⊆ ⊤ from fun _ _ => CoPset.mem_full)
        icases Hs with (Hg | ⟨-, Htkb2, -⟩ | ⟨Hcr, -⟩ | ⟨-, Htkb2, -⟩)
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
          subst hγn
          ihave Hns := (hLaws.newServer ⟨fl, lctx, nh, gs, th, cr⟩ γm ds core lg rfl h3 HEnvOff) $$
            Hpk Hzlg Hcore Hdf2 Hcfe [Hcode HrunS]
          · split
            · iframe Hcode HrunS
            iexact Hcode
          iunfold server.MainLogger.nsStepB at Hns
          -- (#99 boot9) `restart := wal.Exist(…)` passed through: the law's continuation is ours, its `NewServer`
          -- post mapped into the row `Bt` (both the first-start disjunct and the initial check's, by
          -- `srvInitCheckOk_mono_upd`)
          iapply Hns $$ %cfg %cluster %M %pu %cu %fgp %bch %Φe [Hpre]
          · iExactEq Hpre; rfl
          iintro %rb Hwp
          iapply HΦe
          iintro %Φ' HΦ'
          iapply Hwp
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
          · ipureintro; exact hc
          ihave Hconv : I.built γm ⟨fl, lctx, nh, gs, th, cr⟩ ds srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk)
              (memberIdD d i) lm γl -∗ ∃ x, Bt x srv ρ E₀ γl $$ []
          · iintro Hb
            iexists (γm, ds)
            isplitl [Hb]
            · iexact Hb
            rw [show ρ.kv.rlog = (c.view d.cfg.auth).kv.rlog from
              (Robust.serveCongrAt.basic hc.1.1).basic.2.2.2.2.2.2.1]
            isplitr
            · iexact Hhigh
            rw [authExpiryCap_congr d.cfg.auth (Robust.serveCongrAt.basic hc.1.1).basic]
            iExactEq HexpCap; rfl
          icases Hb with (⟨%hrb, Hb⟩ | Hb)
          · ileft
            isplitr
            · ipureintro; exact hrb
            iapply Hconv $$ Hb
          iright
          iapply (srvInitCheckOk_mono_upd srv _ _) $$ [Hb Hconv]
          isplitl [Hb]
          · iexact Hb
          iintro Hq
          imodintro
          iapply Hconv $$ Hq
        · imod Htkb2 with Htkb2
          iexfalso
          iapply token_exclusive (GF := etcdDistGF) γb $$ Htkb Htkb2
        · imod Hcr with Hcr
          iexfalso
          iapply notCrashed_crashed (GF := etcdDistGF) $$ Hnc Hcr
        · imod Htkb2 with Htkb2
          iexfalso
          iapply token_exclusive (GF := etcdDistGF) γb $$ Htkb Htkb2
      -- (batch 3, L8) `Start` by (6) at the names the step chose
      have hStB : ∀ st : Bool, (st = true → m.mayStop = true) → server.MainLogger.startBAt (GF := etcdDistGF) (hG := hG) d.cfg.auth
          (fun srv ρ E₀ γl => iprop(∃ x, Bt x srv ρ E₀ γl)) true lg γn (memberIdD d i) lm high dfL (server.needPub lm g) (wt := wt)
          (stop := st) := by
        intro st hstM
        apply server.MainLogger.startBAt_exists (df := dfL) (pub := server.needPub lm g) (wt := wt) (stop := st)
        intro x
        -- (#99 boot9) `Start` with the gRPC run pool (the monitors run), over the bundle's `CompactHashCheck.spec`
        have h6 := hSt ⟨fl, lctx, nh, gs, th, cr⟩ x.1 x.2 lg rfl
          (EtcdServer.wp_StartPool (hCL ⟨fl, lctx, nh, gs, th, cr⟩).2)
          (by intro _ _ _ _; exact EtcdServer.wp_StartL true (fun _ => (hCL ⟨fl, lctx, nh, gs, th, cr⟩).2)) Hrb48 high st hstM
        subst hγn
        exact h6
      iapply (server.MainLogger.wp_proofRunB (au := d.cfg.auth) (wt := wt) m.mayStop (server.proxyEnvSet.wp_proof os.Getenv.wp_linked)
          server.inCluster.wp_proof (server.serverConfig.wp_proof (server.featureGate.wp_proof etcdstart.features.wp_NewDefaultServerFeatureGate featuregate.featureGate.OverrideDefault.wp_proof))
          config.ServerConfig.wp_WALDir EtcdServer.CorruptionChecker.wp_proof
          (net.Listen.wp_proofProto _root_.Perennial.net.Listen.wp_proof)
          NewPeerHandler_dist.wp_proof PeerServe_dist.wp_proofG
          (server.holdForever.wp_proof time.Sleep.wp_proof) etcdhttp.wp_HandleHealth
          time.Sleep.wp_proof net.Listener.Close.wp_proof EtcdServer.wp_Stop HLv Hmux true _ (fun _ => True) cv lg actual i m c.γ γn
          (memberIdD d i) lm (c.view d.cfg.auth) high
          iprop(startBoth d.cfg.auth g (c.view d.cfg.auth) (memberIdD d i) high ∗
            healthAddrAt (d.cfg.auth || m.mayStop) m.health g (c.view d.cfg.auth).kv)
          (startClaimed d.cfg.auth g (c.view d.cfg.auth) (memberIdD d i) high) HγnN0 Hγndir Hlans Hwf hm Hdir dfL (server.needPub lm g) Addr chk hStB
          (fun h => by simpa [Member.mayStop] using h) (fun h => by rw [hw h]) hServeC
          -- (#102 item 9) the health endpoints, from the KV floor's claim
          (fun st hstM s ρ E₀ γl hc _ => memberHealth_floor EtcdServer.wp_Alarms d.cfg.auth true s ρ E₀ lg γn (memberIdD d i) lm γl g
            (c.view d.cfg.auth) high dfL m.health (Robust.serveCongrAt.basic hc.1).basic
            (d.cfg.auth || m.mayStop) (fun h => by rw [h]) st (fun h => by rw [hstM h, Bool.or_true]))
          -- (#99 boot9) the peer hashKV route's answer contract: the cluster's, its source at the law's `memberOf`
          -- (`serveMemberAt`'s second conjunct, `hkvAnsSrc_member`)
          (Hk := CorruptionCheck.hkvMemberAns ⟨c.γ, [], W64 0⟩ c.γk)
          (HγnHk := by rw [hγn]; exact etcd_dist.memberNet_htie' c.net (dirD d) c.γ c.γk)
          (hSrc := fun s E ρ ρ0 h he => hkvAnsSrc_member (mvcc.api.mvccApi_persistent_law_holds) _ _ s E ρ
            (by rw [he]; exact h.2)
            (by rw [show c.γk.ch0 = apply.alarmChain true false false from Hcok.2.2.2.2.2.1]; rfl))) $$ [Htok HNS Hstart]
      · ihave #Hha : healthAddrAt (d.cfg.auth || m.mayStop) m.health g (c.view d.cfg.auth).kv $$ []
        · iapply (show Addr ⊢ healthAddrAt (d.cfg.auth || m.mayStop) m.health g (c.view d.cfg.auth).kv from hHA)
          iunfold memberDistFacts at Hdf2; icases Hdf2 with ⟨-, #HA, -⟩; iexact HA
        iframe; iframe #
      iexact HΦ
    -- (mainarm) the other arm, etcd's own main: the slot opened at the call, `hEM.start` inside it, the slot closed at its fourth
    -- arm with the arm's keep, then the arm's call
    have hEMc : ∀ (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config), actual.WellFormed → cv.Health' = go!"" →
        {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
            threadTok ∗ configRepr cv actual i ∗ ownInitLb (pkgInitOff grpcFixers ig) ∅ ∗ Rg }}
          (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.EtcdMain)) (Val #cv))
        {{ RET #(); True }} := by
      intro cv Hwf hH
      wp_start_folded as ⟨Htok, #Hcfg, Hown, HRg⟩
      ihave #Hpk : isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server $$ []
      · iPkgInit
      let core := { cv with Auth' := d.cfg.auth }
      ihave #Hcore : configRepr core d i $$ []
      · iunfold configRepr at Hcfg
        icases Hcfg with ⟨%m₀, %h, #Hcl⟩
        iunfold configRepr
        iexists m₀
        isplitr
        · ipureintro
          refine ⟨h.1, ?_⟩
          unfold core
          rw [h.2]
          rfl
        iExactEq Hcl; rfl
      iunfold Rg at HRg
      icases HRg with ⟨#Hdf, #Hcf', Hslot', Htkb, Hlc, Hstart, HrunS, #Hhigh, #HexpCap, Hmet⟩
      iapply (wp_notCrashed_acc _ _ rfl)
      iintro Hnc
      iunfold Robust.memberGenSlotM at Hslot'
      iinv Hslot' with Hs Hclose
      all_goals try exact (show (↑Robust.memberRobustN : CoPset) ⊆ ⊤ from fun _ _ => CoPset.mem_full)
      icases Hs with (Hg | ⟨-, Htkb2, -⟩ | ⟨Hcr, -⟩ | ⟨-, Htkb2, -⟩)
      · icases (lc_split (n := 9) (m := 1)).1 $$ Hlc with ⟨Hlc9, Hl1⟩
        imod lc_fupd_elim_later (E := ⊤ \ ↑Robust.memberRobustN) $$ Hl1 Hg with Hg
        imod (hEM.start ⟨fl, lctx, nh, gs, th, cr⟩ (⊤ \ ↑Robust.memberRobustN)) $$ Hg with ⟨%w, Hk, Hr⟩
        icases (lc_split (n := 8) (m := 1)).1 $$ Hlc9 with ⟨-, Hl1'⟩
        imod Hclose $$ [Hl1' Htkb Hk] with -
        · inext; iright; iright; iright
          iframe Hl1' Htkb
          iexists w
          iexact Hk
        imodintro
        iframe Hnc
        wp_apply (hEM.call ⟨fl, lctx, nh, gs, th, cr⟩ w cv high ig ∅ Hwf hH rfl h3) $$
          [Htok Hown HrunS Hstart Hmet Hr]
        · iframe; iframe #
        iapply HΦ
        all_goals itrivial
      · imod Htkb2 with Htkb2
        iexfalso
        iapply token_exclusive (GF := etcdDistGF) γb $$ Htkb Htkb2
      · imod Hcr with Hcr
        iexfalso
        iapply notCrashed_crashed (GF := etcdDistGF) $$ Hnc Hcr
      · imod Htkb2 with Htkb2
        iexfalso
        iapply token_exclusive (GF := etcdDistGF) γb $$ Htkb Htkb2
    by_cases Hdn : d.discovery = []
    · wp_apply (hrun ⟨fl, lctx, nh, gs, th, cr⟩ iprop(⌜actual.WellFormed⌝ -∗ Rg) (pkgInitOff grpcFixers ig) ∅ v rfl
          (fun lg v' => etcd_dist.server.MainDeploymentLogger.wp_proofRunR wp_WellFormed
            (etcd_dist.server.ConfigOf.wp_proof Deployment.DiscoveryService.wp_proof Deployment.Endpoints.wp_proof) Rg
            (pkgInitOff grpcFixers ig) ∅ v' actual i m lg hm Hdn Hfips (hML lg) hEMc)) $$ [Htok Htkb Hlc4 Hstart HrunS Hown Hmet]
      · iframe; iframe #
        iintro -
        iunfold Rg
        iunfold memberCrash.memberClusterFacts
        isplitr
        · iexact Hdf
        isplitr
        · iexact Hcf
        iframe Htkb Hlc4 Hstart HrunS Hhigh Hcap Hmet
        iunfold Robust.memberGenSlotM
        iexact Hslot
      ipureintro
      rfl
    · -- a deployment with a discovery service: both calls are the arms' (`MemberArms.disc`), at the service's start
      ihave #Hds : discStart (G := G) d $$ []
      · iunfold discAt at Hdisc
        icases Hdisc with (%h | #H)
        · exact absurd h Hdn
        iexact H
      wp_apply (hrun ⟨fl, lctx, nh, gs, th, cr⟩ iprop(⌜actual.WellFormed⌝ -∗ Robust.runRows hEM.toEtcdMainArm γh γb ⟨fl, lctx, nh, gs, th, cr⟩ high ∗ discStart (G := G) d) (pkgInitOff grpcFixers ig) ∅ v rfl
          (fun lg v' => etcd_dist.server.MainDeploymentLogger.wp_proofRunAt wp_WellFormed
            (etcd_dist.server.ConfigOf.wp_proof Deployment.DiscoveryService.wp_proof Deployment.Endpoints.wp_proof)
            iprop(Robust.runRows hEM.toEtcdMainArm γh γb ⟨fl, lctx, nh, gs, th, cr⟩ high ∗ discStart (G := G) d)
            (pkgInitOff grpcFixers ig) ∅ v' actual i m lg hm Hfips
            (fun cv hwf => (hDs Hdn ⟨fl, lctx, nh, gs, th, cr⟩ γh γb high ig ∅ cv hwf rfl h3 HEnvOff).1 lg)
            (fun cv hwf => (hDs Hdn ⟨fl, lctx, nh, gs, th, cr⟩ γh γb high ig ∅ cv hwf rfl h3 HEnvOff).2))) $$ [Htok Htkb Hlc4 Hstart HrunS Hown Hmet]
      · iframe; iframe #
        iintro -
        ihave HR : Rg $$ [Htkb Hlc4 Hstart HrunS Hmet]
        · iunfold Rg
          iunfold memberCrash.memberClusterFacts
          isplitr
          · iexact Hdf
          isplitr
          · iexact Hcf
          iframe Htkb Hlc4 Hstart HrunS Hhigh Hcap Hmet
          iunfold Robust.memberGenSlotM
          iexact Hslot
        iExactEq HR; rfl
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
  imod memberAuthRest_crash d.cfg.auth (c.view d.cfg.auth) (memberIdD d i) $$ [Hstop] with Hauth
  · iframe Hstop Hcr
  imod memberLeaseRest_crash (c.view d.cfg.auth) (memberIdD d i) $$ [HstopL] with Hlease
  · iframe HstopL Hcr
  imod memberKvRest_crash g (c.view d.cfg.auth) $$ [HstopK] with Hkvf
  · iframe HstopK Hcr
  imod spenderRest_crash G ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩
    ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)) $$ [HstopS] with Hsp
  · isplitl [HstopS]
    · iExactEq HstopS; rfl
    iExactEq Hcr; rfl
  iinv Hslot with Hs Hclose
  all_goals try exact (show (↑Robust.memberRobustN : CoPset) ⊆ ⊤ from fun _ _ => CoPset.mem_full)
  icases Hs with (Hg | ⟨Hl1, -, Hb⟩ | Htk2 | ⟨Hl1, -, Hb⟩)
  · -- unbooted: (5), the disk at rest under its later, with the handler's credit
    imod Hclose $$ [Htkh] with -
    · inext; iright; iright; ileft; iframe Hcr Htkh
    iunfold Robust.memberGenR at Hg
    icases Hg with ⟨-, Hg⟩
    imod (hRC ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ V' rfl rfl) $$
      Hcf Hg Hlc Hcr Hrest Hic Hosi with ⟨%γm, %ds', Hd', Hp'⟩
    imodintro
    iunfold Robust.memberPcViewAt
    iframe Hcap Hdisc Hauth Hlease Hkvf
    isplitr [Hsp]
    rotate_left
    · iExactEq Hsp; rfl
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
    · inext; iright; iright; ileft; iframe Hcr Htkh
    ihave Hlc : £ Robust.crashCredits $$ [Hlc Hl4]
    · iapply (lc_split (n := 1) (m := 4)).2; iframe
    imod (hCR ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ V' γm rfl rfl) $$
      Hk Hlc Hcr Hrest Hic Hosi with ⟨%γm', %ds', Hd', Hp'⟩
    imodintro
    iunfold Robust.memberPcViewAt
    iframe Hcap Hdisc Hauth Hlease Hkvf
    isplitr [Hsp]
    rotate_left
    · iExactEq Hsp; rfl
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
  · -- (mainarm) etcd's main ran: the slot's credit strips the later, then the arm's crash with the handler's credit
    imod Hl1 with Hl1
    imod lc_fupd_elim_later (E := ⊤ \ ↑Robust.memberRobustN) $$ Hl1 Hb with Hb
    icases Hb with ⟨%w, Hk⟩
    imod Hclose $$ [Htkh] with -
    · inext; iright; iright; ileft; iframe Hcr Htkh
    imod (hEMcr ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ V' w rfl rfl) $$
      Hk Hlc Hcr Hrest Hic Hosi with Hg'
    imodintro
    iunfold Robust.memberPcViewAt
    iframe Hcap Hdisc Hauth Hlease Hkvf
    isplitr [Hsp]
    rotate_left
    · iExactEq Hsp; rfl
    iunfold Robust.memberPcRD
    isplitl [Hg' Hgs']
    · iunfold Robust.memberPcR
      isplitl [Hg']
      · iunfold Robust.memberGenR at Hg'
        iunfold Robust.memberGenR
        iexact Hg'
      · iexact Hgs'
    · iexact Hdf

/-- `member_crash_boot_R_any_prog` at the member's own program. -/
theorem member_crash_boot_R_any_at_input [HasExt reflectExt] [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    (input d : Deployment) (Hd : d.WellFormed) {lm : lease.Mode} {wt : Bool}
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d) (env : GoString → GoString)
    (HEnv : env go!"ETCD_VERIFY" = go!"") (Hbl : env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (c : ClusterNames) (i : Nat) (m : Member) (hm : d.members[i]? = some m)
    (Hcok : memberClOk (memberClD c d boot) d.cfg.auth lm) (hinj : c.NamesInj)
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : Robust.MemberDiskI etcdDistGF) (g : Option GName) (Addr : IProp etcdDistGF) [Persistent Addr]
    (hHA : Addr ⊢ healthAddrAt (d.cfg.auth || m.mayStop) m.health g c.γk)
    (df : Option (GooseLocalGS etcdDistGF → Loc → apply.AEnv etcdDistGF → IProp etcdDistGF))
    (hLaws : Robust.MemberDiskI.Laws I c d boot i d.cfg.auth lm Addr df (server.needPub lm g) (wt := wt)
      (stop := m.mayStop))
    -- (#102 item 6, 2026-12-24) a member whose program may stop it keeps its stop right: its start is lent (`wt = false`)
    (hw : m.mayStop = true → wt = false)
    (hServe : ∀ L : GooseLocalGS etcdDistGF, Serve_dist.specAtMember (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
      c d.cfg.auth lm m.client (memberIdD d i) g Addr (df.map (· L)))
    -- (#99 boot9, as `member_crash_boot`) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds`
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    -- (mainarm, 2026-12-28) `embed`'s `init()`, which `dist.server`'s initializer runs since it imports `etcdmain`
    (hhost : netutil.GetDefaultHost.law)
    -- (mainarm) the program's other arm, etcd's own main (`server.EtcdMain`), over the interface (`EtcdMainArm.lean`)
    (hEM : Robust.MemberArms I c d (d.withClientPlan input) boot i g Addr) :
    letI := etcdNetExtsCrashInterpD4b
    Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps (serverProg (d.withClientPlan input) i)
      env (Robust.memberPcViewAt (GF := etcdDistGF) I c d boot i g Addr) :=
  member_crash_boot_R_any_prog input d Hd boot Hbf Henv env HEnv Hbl Hfips Hmux c i m hm Hcok hinj I g Addr hHA df hLaws hw hServe
    hCL hhost hEM _ (memberProgOk_server _ i)

theorem member_crash_boot_R_any_at [HasExt reflectExt] [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) {lm : lease.Mode} {wt : Bool}
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d) (env : GoString → GoString)
    (HEnv : env go!"ETCD_VERIFY" = go!"") (Hbl : env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (c : ClusterNames) (i : Nat) (m : Member) (hm : d.members[i]? = some m)
    (Hcok : memberClOk (memberClD c d boot) d.cfg.auth lm) (hinj : c.NamesInj)
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : Robust.MemberDiskI etcdDistGF) (g : Option GName) (Addr : IProp etcdDistGF) [Persistent Addr]
    (hHA : Addr ⊢ healthAddrAt (d.cfg.auth || m.mayStop) m.health g c.γk)
    (df : Option (GooseLocalGS etcdDistGF → Loc → apply.AEnv etcdDistGF → IProp etcdDistGF))
    (hLaws : Robust.MemberDiskI.Laws I c d boot i d.cfg.auth lm Addr df (server.needPub lm g) (wt := wt)
      (stop := m.mayStop))
    -- (#102 item 6, 2026-12-24) a member whose program may stop it keeps its stop right: its start is lent (`wt = false`)
    (hw : m.mayStop = true → wt = false)
    (hServe : ∀ L : GooseLocalGS etcdDistGF, Serve_dist.specAtMember (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
      c d.cfg.auth lm m.client (memberIdD d i) g Addr (df.map (· L)))
    -- (#99 boot9, as `member_crash_boot`) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds`
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    -- (mainarm, 2026-12-28) `embed`'s `init()` and the program's other arm, etcd's own main (`ThmA`'s `_at_input`)
    (hhost : netutil.GetDefaultHost.law)
    (hEM : Robust.MemberArms I c d (d.withClientPlan d) boot i g Addr) :
    letI := etcdNetExtsCrashInterpD4b
    Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps (serverProg d i)
      env (Robust.memberPcViewAt (GF := etcdDistGF) I c d boot i g Addr) :=
  member_crash_boot_R_any_at_input d d Hd boot Hbf Henv env HEnv Hbl Hfips Hmux c i m hm Hcok hinj I g Addr hHA df hLaws hw hServe hCL hhost hEM

set_option maxHeartbeats 6400000 in
theorem member_crash_boot_R_any [HasExt reflectExt] [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) {lm : lease.Mode} {wt : Bool}
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d) (env : GoString → GoString)
    (HEnv : env go!"ETCD_VERIFY" = go!"") (Hbl : env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (c : ClusterNames) (i : Nat) (m : Member) (hm : d.members[i]? = some m)
    (Hcok : memberClOk (memberClD c d boot) d.cfg.auth lm) (hinj : c.NamesInj)
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : Robust.MemberDiskI etcdDistGF) (hLaws : Robust.MemberDiskI.Laws I c d boot i d.cfg.auth lm (wt := wt)
      (stop := m.mayStop))
    -- (#102 item 6, 2026-12-24) a member whose program may stop it keeps its stop right: its start is lent (`wt = false`)
    (hw : m.mayStop = true → wt = false)
    (hServe : ∀ L : GooseLocalGS etcdDistGF, Serve_dist.specAtMode (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) d.cfg.auth lm)
    -- (#99 boot9, as `member_crash_boot`) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds`
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    -- (mainarm, 2026-12-28) `embed`'s `init()` and the program's other arm, etcd's own main (`ThmA`'s `_at_input`)
    (hhost : netutil.GetDefaultHost.law)
    (hEM : Robust.MemberArms I c d (d.withClientPlan d) boot i none (memberAddrD c d i)) :
    letI := etcdNetExtsCrashInterpD4b
    Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps (serverProg d i)
      env (Robust.memberPcView (GF := etcdDistGF) I c d boot i) := by
  have hid : d.ids.getD i (W64 0) = memberId (go!"http://" ++ m.peer) d.token := ids_getD d i m hm
  refine member_crash_boot_R_any_at d Hd boot Hbf Henv env HEnv Hbl Hfips Hmux c i m hm Hcok hinj I none _ (by
    unfold memberAddrD; rw [hid]
    exact withHealth_health d noFloor _ c _ Hd.idsNodup.1 m (List.mem_of_getElem? hm)) (none) hLaws hw ?_ hCL hhost hEM
  intro L
  unfold memberAddrD
  rw [members_getD d i m hm]
  refine Serve_dist.specAtMember_mono (hG := ⟨G, atCtx L⟩) (withHealth_addr d noFloor _ c _ _) ?_
  intro _ _ s ρ E₀ lg γn γl wt hlm hlp hi
  rw [etcdAddrAt_eq_W]
  exact hServe L s m.client ρ E₀ lg γn (memberIdD d i) (c.view d.cfg.auth) γl true wt rfl hlm hlp hi

set_option maxHeartbeats 6400000 in
/-- `member_crash_boot_R_any`, with the deployment's lease mode (`hlm`, unused). -/
theorem member_crash_boot_R [HasExt reflectExt] [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) {lm : lease.Mode} {wt : Bool} (hlm : lmOf d = lm)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d) (env : GoString → GoString)
    (HEnv : env go!"ETCD_VERIFY" = go!"") (Hbl : env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    (c : ClusterNames) (i : Nat) (m : Member) (hm : d.members[i]? = some m)
    (Hcok : memberClOk (memberClD c d boot) d.cfg.auth lm) (hinj : c.NamesInj)
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
    (I : Robust.MemberDiskI etcdDistGF) (hLaws : Robust.MemberDiskI.Laws I c d boot i d.cfg.auth lm (wt := wt)
      (stop := m.mayStop))
    -- (#102 item 6, 2026-12-24) a member whose program may stop it keeps its stop right: its start is lent (`wt = false`)
    (hw : m.mayStop = true → wt = false)
    (hServe : ∀ L : GooseLocalGS etcdDistGF, Serve_dist.specAtMode (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) d.cfg.auth lm)
    -- (#99 boot9, as `member_crash_boot`) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds`
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    -- (mainarm, 2026-12-28) `embed`'s `init()` and the program's other arm, etcd's own main (`ThmA`'s `_at_input`)
    (hhost : netutil.GetDefaultHost.law)
    (hEM : Robust.MemberArms I c d (d.withClientPlan d) boot i none (memberAddrD c d i)) :
    letI := etcdNetExtsCrashInterpD4b
    Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps (serverProg d i)
      env (Robust.memberPcView (GF := etcdDistGF) I c d boot i) :=
  member_crash_boot_R_any d Hd boot Hbf Henv env HEnv Hbl Hfips Hmux c i m hm Hcok hinj I hLaws hw hServe hCL hhost hEM

/-- Whether the deployment's `i`-th member's program may stop it (`Member.mayStop`). -/
def Deployment.mayStopAt (d : Deployment) (i : Nat) : Bool := (d.members[i]?.map Member.mayStop).getD false

theorem Deployment.mayStopAt_member (d : Deployment) {i : Nat} {m : Member} (hm : d.members[i]? = some m) :
    d.mayStopAt i = m.mayStop := by
  unfold Deployment.mayStopAt; rw [hm]; rfl

/-- At a deployment none of whose members may stop, every member's flag is off. -/
theorem Deployment.mayStopAt_none (d : Deployment) (h : ∀ m ∈ d.members, m.mayStop = false) (i : Nat) :
    d.mayStopAt i = false := by
  unfold Deployment.mayStopAt
  cases hm : d.members[i]? with
  | none => rfl
  | some m => exact h m (List.mem_of_getElem? hm)

set_option maxHeartbeats 1600000 in
/-- **The cluster's start with crashing members, over the interface** (`clusterStartDCC` with `hboot`, `hcrash`,
`hNSF`, `hNSC`, `wp_MarshalBoot`, `hBK`, `hCrashC`, `hFirst` and the backend keeps replaced by each member's interface
laws `hLaws`): the same start, each member's generations from `memberPcRD (I c i)`. -/
theorem clusterStartDCC_R_lx_at_prog [HasExt reflectExt] [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    (input d : Deployment) (Hd : d.WellFormed) {lm : lease.Mode} {wt : Bool} (hlx : lm = .none ∨ lmOf d = lm)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (Hrb : receiptBound etcdDistGF ≤ etcdSteps)
    (I : ClusterNames → Nat → Robust.MemberDiskI etcdDistGF) (kf : w64 → Option GName)
    (Addr : ClusterNames → GoString → w64 → IProp etcdDistGF)
    [∀ c a mid, Persistent (Addr c a mid)]
    (hset : addrsSet.law (GF := etcdDistGF) (G := G) d Addr)
    -- (#102 item 9) among them its health address
    (hHA : ∀ (c : ClusterNames) (i : Nat) (m : Member), d.members[i]? = some m →
      Addr c m.client (memberIdD d i) ⊢ healthAddrAt (d.cfg.auth || m.mayStop) m.health (kf (memberIdD d i)) c.γk)
    -- Snapshot readiness is indexed by the Raft names allocated at cluster start.
    (df : ClusterNames → Option (GooseLocalGS etcdDistGF → Loc → apply.AEnv etcdDistGF → IProp etcdDistGF))
    (hLaws : ∀ (c : ClusterNames) (i : Nat), c.γk.cret = cretOf d →
      (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
      Robust.MemberDiskI.StartOk c d boot d.cfg.auth lm →
      Robust.MemberDiskI.Laws (I c i) c d boot i d.cfg.auth lm
        (Addr c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0))) (df c) (server.needPub lm (kf (memberIdD d i))) (wt := wt)
        (stop := d.mayStopAt i))
    -- (#102 item 6, 2026-12-24) as `member_crash_boot_R_any_at_input`'s `hw`, of each member
    (hw : ∀ i, d.mayStopAt i = true → wt = false)
    (hServe : ∀ (c : ClusterNames) (i : Nat) (m : Member), d.members[i]? = some m →
      Robust.MemberDiskI.StartOk c d boot d.cfg.auth lm →
      (c.γ.vs = distPs d ∧ c.γ.cl.leaderIds = GMap.listToSet (distPs d)) →
      ∀ L : GooseLocalGS etcdDistGF, Serve_dist.specAtMember (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        c d.cfg.auth lm m.client (memberIdD d i) (kf (memberIdD d i)) (Addr c m.client (memberIdD d i)) ((df c).map (· L)))
    -- (#99 boot9, as `member_crash_boot`) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds`
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    -- (mainarm, 2026-12-28) `embed`'s `init()` and each member's other arm, etcd's own main (`EtcdMainArm.lean`), at `hLaws`' premises
    (hhost : netutil.GetDefaultHost.law)
    (hEM : ∀ (c : ClusterNames) (i : Nat), c.γk.cret = cretOf d →
      (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
      Robust.MemberDiskI.StartOk c d boot d.cfg.auth lm →
      Robust.MemberArms (I c i) c d (d.withClientPlan input) boot i (kf (memberIdD d i)) (Addr c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0))))
    (prog : Nat → Expr) (hprog : ∀ i, MemberProgOk (G := G) (d.withClientPlan input) i (prog i)) :
    letI := etcdNetExtsCrashInterpD4b; (⊢ discAt d -∗ regCtx -∗ ([∗list] i ↦ _m ∈ d.members, kvFloorFresh (GF := etcdDistGF) (kf (memberIdD d i))) -∗ ([∗list] a ∈ d.members.flatMap Member.addrs, addrUnset a) ={⊤}=∗
      ∃ c : ClusterNames, ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = lm ∧ c.γk.cret = cretOf d ∧ c.NamesInj⌝ ∗
        clusterFactsOf (GF := etcdDistGF) c d.cfg.auth ∗
        (if d.cfg.auth then
          iprop(⌜c.γk.rlog = c.γ.log⌝ ∗
            etcdKV c.γk (kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
            authHistView c.γk [srvAuthSt0])
        else etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
        disarmPend c.γk ∗
        ([∗list] n ∈ cmsD d, Addr c n.client n.id) ∗
        ([∗list] id ∈ d.ids, lease.lessorSlot (GF := etcdDistGF) (c.ls id)) ∗
        ⌜∀ (i : Nat) (m : Member) (env : GoString → GoString), d.members[i]? = some m →
          env go!"ETCD_VERIFY" = go!"" → env go!"GRPC_BINARY_LOG_FILTER" = go!"" →
          Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
            (prog i) env (Robust.memberPcViewAt (GF := etcdDistGF) (I c i) c d boot i (kf (memberIdD d i))
              (Addr c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0))))⌝ ∗
        (authExpiryCap d.cfg.auth c.γk -∗ [∗list] i ↦ m ∈ d.members, ∀ (L : GooseLocalGS etcdDistGF) (σ : state),
          ⌜L.goose_go_local_context = lctx⌝ -∗
          ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
          ⌜ServerStart m σ⌝ -∗
          Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
          ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Robust.memberPcViewAt (GF := etcdDistGF) (I c i) c d boot i (kf (memberIdD d i))
              (Addr c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0))) L)) := by
  have hne : d.members ≠ [] := Hd.members.1
  have hcs := EtcdGrove.leasetiming.clusterStartDC_tie_at (G := G) (GF := etcdDistGF) d Addr hset Hd boot Hbf (by unfold etcdSteps at Hrb; omega) lm
    (fun h => by
      rcases hlx with hn | hlm
      · exact absurd (hn.symm.trans h) (by decide)
      · exact lmOf_revocable_apart Hd (hlm.trans h)) (cretOf d) (cretOf_bootCfg Hd) (cretOf_auth Hd)
  iintro #Hdsc #Hreg Hkvf Hs
  imod hcs $$ Hreg Hs with ⟨%c, %Hids, -, %Hc, #Hcf, Hetcd, Hdar, #Hcs, #Hsl, Hms⟩
  ihave Hms := memberShares_ok c lm d (distPs d) (distCtxs d) boot d.members
    (fun i => (Addr c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0)))) $$ Hms
  icases Hms with ⟨Hms, %Hok⟩
  obtain ⟨cret', Hok⟩ := Hok hne
  obtain ⟨hlog, hlmc, hcret, hinj⟩ := Hc
  have Hcok : memberClOk (memberClD c d boot) d.cfg.auth lm := by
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
  isplitl [Hdar]
  · iexact Hdar
  isplitr
  · iexact Hcs
  isplitr
  · iexact Hsl
  isplitr
  · ipureintro
    intro i m env hm hE hB
    refine member_crash_boot_R_any_prog input d Hd boot Hbf Henv env hE hB Hfips Hmux c i m hm Hcok hinj (I c i)
      (kf (memberIdD d i))
      (Addr c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0)))
      (by rw [members_getD d i m hm]; exact hHA c i m hm) (df c)
      (by rw [← d.mayStopAt_member hm]; exact hLaws c i hcret (ClusterOk.member_grant_prefix Hok hm) ⟨Hcok, Hγb, Hbf⟩)
      (by rw [← d.mayStopAt_member hm]; exact hw i) ?_ hCL hhost
      (hEM c i hcret (ClusterOk.member_grant_prefix Hok hm) ⟨Hcok, Hγb, Hbf⟩) (prog i) (hprog i)
    rw [members_getD d i m hm]
    exact hServe c i m hm ⟨Hcok, Hγb, Hbf⟩ Hids
  iintro #Hcap
  ihave Hms := BigSepL.bigSepL_sep_eqv.2 $$ [$Hms $Hkvf]
  iapply BigSepL.bigSepL_impl $$ Hms
  imodintro
  iintro %i %m %hm ⟨Hsh, Hkvf⟩ %L %σ %hL %hth %hS Hfs Hgs
  have laws := hLaws c i hcret (ClusterOk.member_grant_prefix Hok hm) ⟨Hcok, Hγb, Hbf⟩
  iunfold Robust.memberPcViewAt
  imod memberKvRest_first (GF := etcdDistGF) (kf (memberIdD d i)) (c.view d.cfg.auth) $$ Hkvf with Hkvf
  by_cases h : d.cfg.auth = true ∨ lm ≠ .none
  · imod (laws.firstNames h L m σ hL hm hS) $$ Hsh Hfs Hgs with ⟨⟨Hnames, Hsp⟩, Hpc⟩
    iunfold memberNamesShare at Hnames
    icases Hnames with ⟨Hg, Hslot, Hauth⟩
    isplitr
    · iexact Hcap
    isplitr
    · iexact Hdsc
    isplitl [Hpc]
    · iexact Hpc
    isplitl [Hauth]
    · iunfold memberAuthRest
      cases ha : d.cfg.auth
      · simp only [Bool.cond_false]; imodintro; itrivial
      simp only [Bool.cond_true]
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      imod authon.memberFloorAndHist_init (c.au (memberIdD d i)) c.γk $$ Hauth with ⟨Hfloor, #Hhist⟩
      imodintro
      isplitr
      · iExactEq Hhist; rfl
      iexists []; iExactEq Hfloor; rfl
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    isplitr [Hsp Hkvf]
    · iunfold memberLeaseRest
      by_cases hm' : (c.view d.cfg.auth).kv.lm = .none
      · rw [ite_eq_left hm']; imodintro; itrivial
      rw [ite_eq_right hm']
      imod leaseview.stable_init ((c.view d.cfg.auth).ls (memberIdD d i)) (c.view d.cfg.auth).kv hm' $$ [Hg Hslot] with ⟨#Hs, Hm⟩
      · isplitl [Hg]
        · iExactEq Hg; rfl
        iExactEq Hslot; rfl
      imodintro; iframe Hs; iexists []; iexact Hm
    imodintro
    iframe Hkvf
    iapply spenderRest_first ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i)) $$ Hsp
  imod (laws.first L m σ hL hm hS) $$ Hsh Hfs Hgs with Hpc
  imodintro; iframe Hcap Hdsc Hpc Hkvf
  iunfold memberLeaseRest
  have hm' : (c.view d.cfg.auth).kv.lm = lm := Hcok.2.2.2.2.2.2.2.2.1
  have hn : lm = .none := Classical.byContradiction (fun he => h (.inr he))
  rw [ite_eq_left (hm'.trans hn)]
  iunfold memberAuthRest
  have ha : d.cfg.auth = false := Bool.eq_false_iff.mpr (fun ht => h (.inl ht))
  iunfold spenderRest
  have hn' : c.γk.lm ≠ .revocable := by rw [show c.γk.lm = lm from hm', hn]; decide
  rw [ha, Bool.cond_false, ite_eq_right hn']
  isplitr
  · itrivial
  isplitr <;> itrivial

/-- `clusterStartDCC_R_lx_at_prog` at the members' own programs. -/
theorem clusterStartDCC_R_lx_at_input [HasExt reflectExt] [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    (input d : Deployment) (Hd : d.WellFormed) {lm : lease.Mode} {wt : Bool} (hlx : lm = .none ∨ lmOf d = lm)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (Hrb : receiptBound etcdDistGF ≤ etcdSteps)
    (I : ClusterNames → Nat → Robust.MemberDiskI etcdDistGF) (kf : w64 → Option GName)
    (Addr : ClusterNames → GoString → w64 → IProp etcdDistGF)
    [∀ c a mid, Persistent (Addr c a mid)]
    (hset : addrsSet.law (GF := etcdDistGF) (G := G) d Addr)
    -- (#102 item 9) among them its health address
    (hHA : ∀ (c : ClusterNames) (i : Nat) (m : Member), d.members[i]? = some m →
      Addr c m.client (memberIdD d i) ⊢ healthAddrAt (d.cfg.auth || m.mayStop) m.health (kf (memberIdD d i)) c.γk)
    -- Snapshot readiness is indexed by the Raft names allocated at cluster start.
    (df : ClusterNames → Option (GooseLocalGS etcdDistGF → Loc → apply.AEnv etcdDistGF → IProp etcdDistGF))
    (hLaws : ∀ (c : ClusterNames) (i : Nat), c.γk.cret = cretOf d →
      (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
      Robust.MemberDiskI.StartOk c d boot d.cfg.auth lm →
      Robust.MemberDiskI.Laws (I c i) c d boot i d.cfg.auth lm
        (Addr c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0))) (df c) (server.needPub lm (kf (memberIdD d i))) (wt := wt)
        (stop := d.mayStopAt i))
    -- (#102 item 6, 2026-12-24) as `member_crash_boot_R_any_at_input`'s `hw`, of each member
    (hw : ∀ i, d.mayStopAt i = true → wt = false)
    (hServe : ∀ (c : ClusterNames) (i : Nat) (m : Member), d.members[i]? = some m →
      Robust.MemberDiskI.StartOk c d boot d.cfg.auth lm →
      (c.γ.vs = distPs d ∧ c.γ.cl.leaderIds = GMap.listToSet (distPs d)) →
      ∀ L : GooseLocalGS etcdDistGF, Serve_dist.specAtMember (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        c d.cfg.auth lm m.client (memberIdD d i) (kf (memberIdD d i)) (Addr c m.client (memberIdD d i)) ((df c).map (· L)))
    -- (#99 boot9, as `member_crash_boot`) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds`
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    -- (mainarm, 2026-12-28) `embed`'s `init()` and each member's other arm, etcd's own main (`EtcdMainArm.lean`), at `hLaws`' premises
    (hhost : netutil.GetDefaultHost.law)
    (hEM : ∀ (c : ClusterNames) (i : Nat), c.γk.cret = cretOf d →
      (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
      Robust.MemberDiskI.StartOk c d boot d.cfg.auth lm →
      Robust.MemberArms (I c i) c d (d.withClientPlan input) boot i (kf (memberIdD d i)) (Addr c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0)))) :
    letI := etcdNetExtsCrashInterpD4b; (⊢ discAt d -∗ regCtx -∗ ([∗list] i ↦ _m ∈ d.members, kvFloorFresh (GF := etcdDistGF) (kf (memberIdD d i))) -∗ ([∗list] a ∈ d.members.flatMap Member.addrs, addrUnset a) ={⊤}=∗
      ∃ c : ClusterNames, ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = lm ∧ c.γk.cret = cretOf d ∧ c.NamesInj⌝ ∗
        clusterFactsOf (GF := etcdDistGF) c d.cfg.auth ∗
        (if d.cfg.auth then
          iprop(⌜c.γk.rlog = c.γ.log⌝ ∗
            etcdKV c.γk (kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
            authHistView c.γk [srvAuthSt0])
        else etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
        disarmPend c.γk ∗
        ([∗list] n ∈ cmsD d, Addr c n.client n.id) ∗
        ([∗list] id ∈ d.ids, lease.lessorSlot (GF := etcdDistGF) (c.ls id)) ∗
        ⌜∀ (i : Nat) (m : Member) (env : GoString → GoString), d.members[i]? = some m →
          env go!"ETCD_VERIFY" = go!"" → env go!"GRPC_BINARY_LOG_FILTER" = go!"" →
          Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
            (serverProg (d.withClientPlan input) i) env (Robust.memberPcViewAt (GF := etcdDistGF) (I c i) c d boot i (kf (memberIdD d i))
              (Addr c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0))))⌝ ∗
        (authExpiryCap d.cfg.auth c.γk -∗ [∗list] i ↦ m ∈ d.members, ∀ (L : GooseLocalGS etcdDistGF) (σ : state),
          ⌜L.goose_go_local_context = lctx⌝ -∗
          ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
          ⌜ServerStart m σ⌝ -∗
          Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
          ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Robust.memberPcViewAt (GF := etcdDistGF) (I c i) c d boot i (kf (memberIdD d i))
              (Addr c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0))) L)) :=
  clusterStartDCC_R_lx_at_prog input d Hd hlx boot Hbf Henv Hfips Hmux Hrb I kf Addr hset hHA df hLaws hw hServe hCL hhost hEM _
    (fun i => memberProgOk_server _ i)

theorem clusterStartDCC_R_lx_at [HasExt reflectExt] [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) {lm : lease.Mode} {wt : Bool} (hlx : lm = .none ∨ lmOf d = lm)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (Hrb : receiptBound etcdDistGF ≤ etcdSteps)
    (I : ClusterNames → Nat → Robust.MemberDiskI etcdDistGF) (kf : w64 → Option GName)
    (Addr : ClusterNames → GoString → w64 → IProp etcdDistGF)
    [∀ c a mid, Persistent (Addr c a mid)]
    (hset : addrsSet.law (GF := etcdDistGF) (G := G) d Addr)
    -- (#102 item 9) among them its health address
    (hHA : ∀ (c : ClusterNames) (i : Nat) (m : Member), d.members[i]? = some m →
      Addr c m.client (memberIdD d i) ⊢ healthAddrAt (d.cfg.auth || m.mayStop) m.health (kf (memberIdD d i)) c.γk)
    (df : Option (GooseLocalGS etcdDistGF → Loc → apply.AEnv etcdDistGF → IProp etcdDistGF))
    (hLaws : ∀ (c : ClusterNames) (i : Nat), c.γk.cret = cretOf d →
      (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
      Robust.MemberDiskI.StartOk c d boot d.cfg.auth lm →
      Robust.MemberDiskI.Laws (I c i) c d boot i d.cfg.auth lm
        (Addr c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0))) df (server.needPub lm (kf (memberIdD d i))) (wt := wt)
        (stop := d.mayStopAt i))
    -- (#102 item 6, 2026-12-24) as `member_crash_boot_R_any_at_input`'s `hw`, of each member
    (hw : ∀ i, d.mayStopAt i = true → wt = false)
    (hServe : ∀ (c : ClusterNames) (i : Nat) (m : Member), d.members[i]? = some m →
      Robust.MemberDiskI.StartOk c d boot d.cfg.auth lm →
      ∀ L : GooseLocalGS etcdDistGF, Serve_dist.specAtMember (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        c d.cfg.auth lm m.client (memberIdD d i) (kf (memberIdD d i)) (Addr c m.client (memberIdD d i)) (df.map (· L)))
    -- (#99 boot9, as `member_crash_boot`) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds`
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    -- (mainarm, 2026-12-28) `embed`'s `init()` and each member's other arm, etcd's own main (`EtcdMainArm.lean`), at `hLaws`' premises
    (hhost : netutil.GetDefaultHost.law)
    (hEM : ∀ (c : ClusterNames) (i : Nat), c.γk.cret = cretOf d →
      (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
      Robust.MemberDiskI.StartOk c d boot d.cfg.auth lm →
      Robust.MemberArms (I c i) c d (d.withClientPlan d) boot i (kf (memberIdD d i)) (Addr c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0)))) :
    letI := etcdNetExtsCrashInterpD4b; (⊢ discAt d -∗ regCtx -∗ ([∗list] i ↦ _m ∈ d.members, kvFloorFresh (GF := etcdDistGF) (kf (memberIdD d i))) -∗ ([∗list] a ∈ d.members.flatMap Member.addrs, addrUnset a) ={⊤}=∗
      ∃ c : ClusterNames, ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = lm ∧ c.γk.cret = cretOf d ∧ c.NamesInj⌝ ∗
        clusterFactsOf (GF := etcdDistGF) c d.cfg.auth ∗
        (if d.cfg.auth then
          iprop(⌜c.γk.rlog = c.γ.log⌝ ∗
            etcdKV c.γk (kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
            authHistView c.γk [srvAuthSt0])
        else etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
        disarmPend c.γk ∗
        ([∗list] n ∈ cmsD d, Addr c n.client n.id) ∗
        ([∗list] id ∈ d.ids, lease.lessorSlot (GF := etcdDistGF) (c.ls id)) ∗
        ⌜∀ (i : Nat) (m : Member) (env : GoString → GoString), d.members[i]? = some m →
          env go!"ETCD_VERIFY" = go!"" → env go!"GRPC_BINARY_LOG_FILTER" = go!"" →
          Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
            (serverProg d i) env (Robust.memberPcViewAt (GF := etcdDistGF) (I c i) c d boot i (kf (memberIdD d i))
              (Addr c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0))))⌝ ∗
        (authExpiryCap d.cfg.auth c.γk -∗ [∗list] i ↦ m ∈ d.members, ∀ (L : GooseLocalGS etcdDistGF) (σ : state),
          ⌜L.goose_go_local_context = lctx⌝ -∗
          ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
          ⌜ServerStart m σ⌝ -∗
          Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
          ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Robust.memberPcViewAt (GF := etcdDistGF) (I c i) c d boot i (kf (memberIdD d i))
              (Addr c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0))) L)) :=
  clusterStartDCC_R_lx_at_input d d Hd hlx boot Hbf Henv Hfips Hmux Hrb I kf Addr hset hHA
    (fun _ => df) hLaws hw (fun c i m hm hs _ => hServe c i m hm hs) hCL hhost hEM

set_option maxHeartbeats 1600000 in
theorem clusterStartDCC_R_lx_prog [HasExt reflectExt] [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) {lm : lease.Mode} {wt : Bool} (hlx : lm = .none ∨ lmOf d = lm)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (Hrb : receiptBound etcdDistGF ≤ etcdSteps)
    (I : ClusterNames → Nat → Robust.MemberDiskI etcdDistGF)
    (hLaws : ∀ (c : ClusterNames) (i : Nat), c.γk.cret = cretOf d →
      (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
      Robust.MemberDiskI.StartOk c d boot d.cfg.auth lm →
      Robust.MemberDiskI.Laws (I c i) c d boot i d.cfg.auth lm (wt := wt) (stop := d.mayStopAt i))
    -- (#102 item 6, 2026-12-24) as `member_crash_boot_R_any_at_input`'s `hw`, of each member
    (hw : ∀ i, d.mayStopAt i = true → wt = false)
    (hServe : ∀ L : GooseLocalGS etcdDistGF, Serve_dist.specAtMode (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) d.cfg.auth lm)
    -- (#99 boot9, as `member_crash_boot`) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds`
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    -- (mainarm, 2026-12-28) `embed`'s `init()` and each member's other arm, etcd's own main (`EtcdMainArm.lean`), at `hLaws`' premises
    (hhost : netutil.GetDefaultHost.law)
    (hEM : ∀ (c : ClusterNames) (i : Nat), c.γk.cret = cretOf d →
      (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
      Robust.MemberDiskI.StartOk c d boot d.cfg.auth lm →
      Robust.MemberArms (I c i) c d (d.withClientPlan d) boot i none (memberAddrD c d i))
    (prog : Nat → Expr) (hprog : ∀ i, MemberProgOk (G := G) d i (prog i)) :
    letI := etcdNetExtsCrashInterpD4b; (⊢ discAt d -∗ regCtx -∗ ([∗list] a ∈ d.members.flatMap Member.addrs, addrUnset a) ={⊤}=∗
      ∃ c : ClusterNames, ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = lm ∧ c.γk.cret = cretOf d ∧ c.NamesInj⌝ ∗
        clusterFactsOf (GF := etcdDistGF) c d.cfg.auth ∗
        (if d.cfg.auth then
          iprop(⌜c.γk.rlog = c.γ.log⌝ ∗
            etcdKV c.γk (kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
            authHistView c.γk [srvAuthSt0])
        else etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
        clientSvcFacts (cmsD d) (c.view d.cfg.auth) ∗
        ([∗list] id ∈ d.ids, lease.lessorSlot (GF := etcdDistGF) (c.ls id)) ∗
        ⌜∀ (i : Nat) (m : Member) (env : GoString → GoString), d.members[i]? = some m →
          env go!"ETCD_VERIFY" = go!"" → env go!"GRPC_BINARY_LOG_FILTER" = go!"" →
          Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
            (prog i) env (Robust.memberPcView (GF := etcdDistGF) (I c i) c d boot i)⌝ ∗
        (authExpiryCap d.cfg.auth c.γk -∗ [∗list] i ↦ m ∈ d.members, ∀ (L : GooseLocalGS etcdDistGF) (σ : state),
          ⌜L.goose_go_local_context = lctx⌝ -∗
          ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
          ⌜ServerStart m σ⌝ -∗
          Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
          ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Robust.memberPcView (GF := etcdDistGF) (I c i) c d boot i L)) := by
  have h := clusterStartDCC_R_lx_at_prog d d Hd hlx boot Hbf Henv Hfips Hmux Hrb I noFloor
    (withHealth d noFloor fun c a mid => etcdAddrAt (GF := etcdDistGF) a (c.view d.cfg.auth) mid)
    (addrsSet_withHealth d Hd.idsNodup.1 noFloor _ fun c => clientsAt_start (GF := etcdDistGF) (c.view d.cfg.auth))
    (withHealth_member d Hd.idsNodup.1 noFloor _) (fun _ => none) hLaws hw ?_ hCL hhost hEM prog hprog
  · unfold clientSvcFacts Robust.memberPcView
    iintro #Hdsc #Hreg Hs
    imod h $$ Hdsc Hreg [] Hs with ⟨%c, H1, Hf, Hkv, -, Hcs, H⟩
    · iapply kvFloorsFresh_none d.members (memberIdD d)
    imodintro
    iexists c
    iframe H1 Hf Hkv
    isplitl [Hcs]
    · iapply withHealth_addrs d noFloor (fun c a mid => etcdAddrAt (GF := etcdDistGF) a (c.view d.cfg.auth) mid) c $$ Hcs
    iExactEq H; rfl
  intro c i m hm hs _ L
  refine Serve_dist.specAtMember_mono (hG := ⟨G, atCtx L⟩) (withHealth_addr d noFloor _ c _ _) ?_
  intro _ _ s ρ E₀ lg γn γl wt hlm hlp hi
  rw [etcdAddrAt_eq_W]
  exact hServe L s m.client ρ E₀ lg γn (memberIdD d i) (c.view d.cfg.auth) γl true wt rfl hlm hlp hi

/-- `clusterStartDCC_R_lx_prog` at the members' own programs. -/
theorem clusterStartDCC_R_lx [HasExt reflectExt] [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) {lm : lease.Mode} {wt : Bool} (hlx : lm = .none ∨ lmOf d = lm)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (Hrb : receiptBound etcdDistGF ≤ etcdSteps)
    (I : ClusterNames → Nat → Robust.MemberDiskI etcdDistGF)
    (hLaws : ∀ (c : ClusterNames) (i : Nat), c.γk.cret = cretOf d →
      (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
      Robust.MemberDiskI.StartOk c d boot d.cfg.auth lm →
      Robust.MemberDiskI.Laws (I c i) c d boot i d.cfg.auth lm (wt := wt) (stop := d.mayStopAt i))
    -- (#102 item 6, 2026-12-24) as `member_crash_boot_R_any_at_input`'s `hw`, of each member
    (hw : ∀ i, d.mayStopAt i = true → wt = false)
    (hServe : ∀ L : GooseLocalGS etcdDistGF, Serve_dist.specAtMode (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) d.cfg.auth lm)
    -- (#99 boot9, as `member_crash_boot`) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds`
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    -- (mainarm, 2026-12-28) `embed`'s `init()` and each member's other arm, etcd's own main (`EtcdMainArm.lean`), at `hLaws`' premises
    (hhost : netutil.GetDefaultHost.law)
    (hEM : ∀ (c : ClusterNames) (i : Nat), c.γk.cret = cretOf d →
      (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
      Robust.MemberDiskI.StartOk c d boot d.cfg.auth lm →
      Robust.MemberArms (I c i) c d (d.withClientPlan d) boot i none (memberAddrD c d i)) :
    letI := etcdNetExtsCrashInterpD4b; (⊢ discAt d -∗ regCtx -∗ ([∗list] a ∈ d.members.flatMap Member.addrs, addrUnset a) ={⊤}=∗
      ∃ c : ClusterNames, ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = lm ∧ c.γk.cret = cretOf d ∧ c.NamesInj⌝ ∗
        clusterFactsOf (GF := etcdDistGF) c d.cfg.auth ∗
        (if d.cfg.auth then
          iprop(⌜c.γk.rlog = c.γ.log⌝ ∗
            etcdKV c.γk (kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
            authHistView c.γk [srvAuthSt0])
        else etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
        clientSvcFacts (cmsD d) (c.view d.cfg.auth) ∗
        ([∗list] id ∈ d.ids, lease.lessorSlot (GF := etcdDistGF) (c.ls id)) ∗
        ⌜∀ (i : Nat) (m : Member) (env : GoString → GoString), d.members[i]? = some m →
          env go!"ETCD_VERIFY" = go!"" → env go!"GRPC_BINARY_LOG_FILTER" = go!"" →
          Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
            (serverProg d i) env (Robust.memberPcView (GF := etcdDistGF) (I c i) c d boot i)⌝ ∗
        (authExpiryCap d.cfg.auth c.γk -∗ [∗list] i ↦ m ∈ d.members, ∀ (L : GooseLocalGS etcdDistGF) (σ : state),
          ⌜L.goose_go_local_context = lctx⌝ -∗
          ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
          ⌜ServerStart m σ⌝ -∗
          Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
          ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Robust.memberPcView (GF := etcdDistGF) (I c i) c d boot i L)) :=
  clusterStartDCC_R_lx_prog d Hd hlx boot Hbf Henv Hfips Hmux Hrb I hLaws hw hServe hCL hhost hEM _ (memberProgOk_server d)

set_option maxHeartbeats 1600000 in
/-- `clusterStartDCC_R_lx` at the deployment's own lease mode. -/
theorem clusterStartDCC_R [HasExt reflectExt] [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) {lm : lease.Mode} {wt : Bool} (hlm : lmOf d = lm)
    (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (Hrb : receiptBound etcdDistGF ≤ etcdSteps)
    (I : ClusterNames → Nat → Robust.MemberDiskI etcdDistGF)
    (hLaws : ∀ (c : ClusterNames) (i : Nat), c.γk.cret = cretOf d →
      (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
      Robust.MemberDiskI.StartOk c d boot d.cfg.auth lm →
      Robust.MemberDiskI.Laws (I c i) c d boot i d.cfg.auth lm (wt := wt) (stop := d.mayStopAt i))
    -- (#102 item 6, 2026-12-24) as `member_crash_boot_R_any_at_input`'s `hw`, of each member
    (hw : ∀ i, d.mayStopAt i = true → wt = false)
    (hServe : ∀ L : GooseLocalGS etcdDistGF, Serve_dist.specAtMode (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) d.cfg.auth lm)
    -- (#99 boot9, as `member_crash_boot`) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds`
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    -- (mainarm, 2026-12-28) `embed`'s `init()` and each member's other arm, etcd's own main (`EtcdMainArm.lean`), at `hLaws`' premises
    (hhost : netutil.GetDefaultHost.law)
    (hEM : ∀ (c : ClusterNames) (i : Nat), c.γk.cret = cretOf d →
      (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
      Robust.MemberDiskI.StartOk c d boot d.cfg.auth lm →
      Robust.MemberArms (I c i) c d (d.withClientPlan d) boot i none (memberAddrD c d i)) :
    letI := etcdNetExtsCrashInterpD4b; (⊢ discAt d -∗ regCtx -∗ ([∗list] a ∈ d.members.flatMap Member.addrs, addrUnset a) ={⊤}=∗
      ∃ c : ClusterNames, ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = lm ∧ c.γk.cret = cretOf d ∧ c.NamesInj⌝ ∗
        clusterFactsOf (GF := etcdDistGF) c d.cfg.auth ∗
        (if d.cfg.auth then
          iprop(⌜c.γk.rlog = c.γ.log⌝ ∗
            etcdKV c.γk (kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
            authHistView c.γk [srvAuthSt0])
        else etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
        clientSvcFacts (cmsD d) (c.view d.cfg.auth) ∗
        ([∗list] id ∈ d.ids, lease.lessorSlot (GF := etcdDistGF) (c.ls id)) ∗
        ⌜∀ (i : Nat) (m : Member) (env : GoString → GoString), d.members[i]? = some m →
          env go!"ETCD_VERIFY" = go!"" → env go!"GRPC_BINARY_LOG_FILTER" = go!"" →
          Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
            (serverProg d i) env (Robust.memberPcView (GF := etcdDistGF) (I c i) c d boot i)⌝ ∗
        (authExpiryCap d.cfg.auth c.γk -∗ [∗list] i ↦ m ∈ d.members, ∀ (L : GooseLocalGS etcdDistGF) (σ : state),
          ⌜L.goose_go_local_context = lctx⌝ -∗
          ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
          ⌜ServerStart m σ⌝ -∗
          Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
          ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Robust.memberPcView (GF := etcdDistGF) (I c i) c d boot i L)) :=
  clusterStartDCC_R_lx d Hd (Or.inr hlm) boot Hbf Henv Hfips Hmux Hrb I hLaws hw hServe hCL hhost hEM

set_option maxHeartbeats 1600000 in
/-- Reindex the same initial shares for the actual machines, independently
of which service table each member publishes. -/
theorem etcdBootC_of_shares [HasExt reflectExt] [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed)
    (σs σc σn : List state) (Hp : BootPremisesAt d σs σc σn) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
      [ρ : github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS]
      (boot : List LogEntry) (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF),
    (∀ (i : Nat) (m : Member) (env : GoString → GoString), d.members[i]? = some m →
      env go!"ETCD_VERIFY" = go!"" → env go!"GRPC_BINARY_LOG_FILTER" = go!"" →
      Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
        (serverProg d i) env (Pc i)) →
    ⊢ ([∗list] i ↦ m ∈ d.members, ∀ (L : GooseLocalGS etcdDistGF) (σ : state),
          ⌜L.goose_go_local_context = lctx⌝ -∗
          ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
          ⌜ServerStart m σ⌝ -∗
          Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
          ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) -∗
      ([∗list] j ↦ _w ∈ d.workloads, startShares (Gg := G) (ρ := ρ) d boot (d.members.length + j)) -∗
      ([∗list] n ↦ _x ∈ d.nodeList,
        startShares (Gg := G) (ρ := ρ) d boot (d.members.length + d.workloads.length + n)) ={⊤}=∗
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
          [∗list] j ↦ _m ∈ clients d σc ++ nodeMachines d σn, Ps j := by
  intro G π ρ boot Pc Hwp
  obtain ⟨_, _, _, Hσs, Hσc, Hσn, HEnv, Hbinlog⟩ := Hp
  iintro Hfirst HO HN
  have hsl : (servers d σs).length = d.members.length := by simp [servers, Hσs.1]
  have hcl : (clients d σc).length = d.workloads.length := by simp [clients, Hσc.1]
  have hW := workloads_length_le Hd
  have hN := nodeList_length_lt Hd
  -- each member's start state: the member's `ServerStart`
  have hst : ∀ (i : Nat) (m : Expr × state), (servers d σs)[i]? = some m →
      ∃ (hi : i < d.members.length), m = (serverProg d i, σs[i]'(by rw [Hσs.1]; exact hi)) ∧
        ServerStart d.members[i] σs[i] := by
    intro i m hm
    unfold servers at hm
    rw [List.getElem?_mapIdx] at hm
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hm
    obtain ⟨hiσ, rfl⟩ := List.getElem?_eq_some_iff.1 hσ
    have hi : i < d.members.length := by rw [← Hσs.1]; exact hiσ
    exact ⟨hi, rfl, Hσs.2 (d.members[i], σs[i]) (List.mem_iff_getElem.mpr
      ⟨i, by simp [List.length_zip]; omega, by simp [List.getElem_zip]⟩)⟩
  imodintro
  iexists Pc,
    (fun j => startShares (GF := etcdDistGF) (ρ := ρ) d boot (d.members.length + j))
  isplitr
  · ipureintro
    intro i m hm
    obtain ⟨hi, rfl, -⟩ := hst i m hm
    exact Hwp i d.members[i] _ (List.getElem?_eq_getElem hi) (HEnv _ (List.getElem_mem _))
      (Hbinlog _ (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem _))))
  isplitr
  · ipureintro
    intro j m hm
    rcases Nat.lt_or_ge j d.workloads.length with hj | hj
    · rw [List.getElem?_append_left (by omega)] at hm
      unfold clients at hm
      rw [List.getElem?_mapIdx] at hm
      obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hm
      show Net.DistBootWpSLT etcdThreads 0 etcdSteps (clientProg d j) σ
        (startShares (GF := etcdDistGF) (ρ := ρ) d boot (d.members.length + j))
      rw [startShares_orch (by omega), ← orchShareF_at d j (by omega)]
      exact orchBoot d Hfips j σ
        (Hbinlog _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? hσ)))) ρ
    · obtain ⟨n, rfl⟩ : ∃ n, j = d.workloads.length + n := ⟨j - d.workloads.length, by omega⟩
      rw [List.getElem?_append_right (by omega), hcl, Nat.add_sub_cancel_left] at hm
      unfold nodeMachines at hm
      rw [List.getElem?_mapIdx] at hm
      obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hm
      have hn : n < d.nodeList.length := by
        have := (List.getElem?_eq_some_iff.1 hσ).1
        simp [Hσn.1] at this
        omega
      show Net.DistBootWpSLT etcdThreads 0 etcdSteps (nodeProg d n) σ
        (startShares (GF := etcdDistGF) (ρ := ρ) d boot (d.members.length + (d.workloads.length + n)))
      rw [← Nat.add_assoc, startShares_node, ← nodeShareF_at d n (by omega)]
      exact nodeBoot d Hfips n σ
        (Hbinlog _ (List.mem_append_right _ (List.mem_of_getElem? hσ))) ρ
  isplitl [Hfirst]
  · ihave Hfirst := (BigSepL.bigSepL_mono
      (Ψ := fun i _ => iprop(∀ (L : GooseLocalGS etcdDistGF) (σ : state),
        ⌜L.goose_go_local_context = lctx⌝ -∗
        ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
        ⌜∃ (hi : i < d.members.length), ServerStart d.members[i] σ⌝ -∗
        Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
        ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L))
      (fun {i m} hm => by
        iintro H %L %σ %hL %hth %hS Hfs Hgs
        obtain ⟨hi, hS⟩ := hS
        have hm' := List.getElem?_eq_some_iff.1 hm
        obtain ⟨-, rfl⟩ := hm'
        iapply H $$ %L %σ %hL %hth %hS Hfs Hgs)) $$ Hfirst
    ihave Hfirst := cls_bigSepL_idx _ d.members (servers d σs) hsl.symm $$ Hfirst
    iapply (BigSepL.bigSepL_mono (fun {i m} hm => ?_)) $$ Hfirst
    iintro H %L %hL %hth Hfs Hgs
    obtain ⟨hi, rfl, hS⟩ := hst i m hm
    iapply H $$ %L %_ %hL %hth %(⟨hi, hS⟩ : ∃ (hi : i < d.members.length), ServerStart d.members[i] _) Hfs Hgs
  · iapply BigSepL.bigSepL_append.2
    isplitl [HO]
    · iapply (cls_bigSepL_idx (fun j => startShares (GF := etcdDistGF) (ρ := ρ) d boot (d.members.length + j))
        d.workloads (clients d σc) hcl.symm) $$ HO
    · rw [hcl]
      iapply (cls_bigSepL_idx
        (fun n => startShares (GF := etcdDistGF) (ρ := ρ) d boot (d.members.length + (n + d.workloads.length)))
        d.nodeList (nodeMachines d σn) (by simp [nodeMachines, Hσn.1]))
      iapply (BigSepL.bigSepL_mono
        (Φ := fun n _ => startShares (GF := etcdDistGF) (ρ := ρ) d boot (d.members.length + d.workloads.length + n))
        (fun {n x} _ => by rw [Nat.add_assoc, Nat.add_comm d.workloads.length n])) $$ HN

set_option maxHeartbeats 1600000 in
/-- The cluster allocates the retention used by the deployment. Both the initial
generation and every restart pass this equality to the member's laws. -/
theorem etcdBootCMode_R_retention [HasExt reflectExt] [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (hlegacy : d.NoMaint) {lm : lease.Mode} {wt : Bool} (hlm : lmOf d = lm)
    (σs σc σn : List state) (Hp : BootPremisesAt d σs σc σn) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") (hhost : netutil.GetDefaultHost.law) :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
    ∀ (I : NetProtoGS → List LogEntry → ClusterNames → Nat → Robust.MemberDiskI etcdDistGF),
    (∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat), c.γk.cret = cretOf d →
      (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
      Robust.MemberDiskI.StartOk c d boot d.cfg.auth lm →
      Robust.MemberDiskI.Laws (I π boot c i) c d boot i d.cfg.auth lm (wt := wt) (stop := d.mayStopAt i)) →
    -- (#102 item 6, 2026-12-24) a member whose program may stop it has a lent start
    (∀ i, d.mayStopAt i = true → wt = false) →
    (∀ [π : NetProtoGS] (L : GooseLocalGS etcdDistGF),
      Serve_dist.specAtMode (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) d.cfg.auth lm) →
    (∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) →
    -- (mainarm, 2026-12-28) each member's other arm, etcd's own main (`EtcdMainArm.lean`), at the laws' premises
    (∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat), c.γk.cret = cretOf d →
      (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
      Robust.MemberDiskI.StartOk c d boot d.cfg.auth lm →
      Robust.MemberArms (I π boot c i) c d (d.withClientPlan d) boot i none (memberAddrD c d i)) →
      ∀ [π : NetProtoGS], ⊢ regCtx -∗ discAt d -∗ ([∗list] a ∈ d.addrs, Net.addrUnset a) ={⊤}=∗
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
          [∗list] j ↦ _m ∈ clients d σc ++ nodeMachines d σn, Ps j := by
  intro G hb I hLaws hw hServe hCL hEM π
  obtain ⟨boot, Hbf, Henv, Hσs, Hσc, Hσn, HEnv, Hbinlog⟩ := id Hp
  have hrb : receiptBound etcdDistGF ≤ 2 ^ 60 := by unfold etcdSteps at hb; omega
  have hV := etcd_putget_dist.wenv_nonempty (GF := etcdDistGF) mvcc.api.mvccApi_names_nonempty_law_holds
  iintro #Hreg #Hdsc Hs
  simp only [Deployment.addrs]
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hm, Hn⟩
  have hcs := clusterStartDCC_R d Hd hlm boot Hbf Henv Hfips Hmux hb (I π boot)
    (fun c i => hLaws boot c i) hw hServe hCL hhost (fun c i => hEM boot c i)
  imod hcs $$ Hdsc Hreg Hm with ⟨%c, %Hc, #Hcf, Hetcd, #Hcs, #Hsl, %Hwp, Hfirst⟩
  obtain ⟨hlog, hlmc, hcmpc, hcret, hinj⟩ := Hc
  imod (etcd_start_stable_modes (GF := etcdDistGF) d hlegacy Hd boot Hbf hrb hV EtcdGrove.rpctypesEtcdError_asTarget c
      ⟨hlog, by rw [hlmc, hlm], hcmpc, hcret, hinj⟩) $$ Hreg [Hcf] [Hetcd] [Hcs] [Hsl] Hn
    with ⟨%ρ, #Hcap, HO, HN⟩
  · iexact Hcf
  · iexact Hetcd
  · iexact Hcs
  · iexact Hsl
  ihave Hfirst := Hfirst $$ Hcap
  iapply (etcdBootC_of_shares d Hd σs σc σn Hp Hfips Hmux boot
    (fun i => Robust.memberPcView (GF := etcdDistGF) (I π boot c i) c d boot i) Hwp) $$ Hfirst HO HN

set_option maxHeartbeats 1600000 in
/-- `etcdBootCMode_R_retention` at a deployment without a discovery service, from the addresses alone. -/
theorem etcdBootCMode_R_direct [HasExt reflectExt] [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    (d : Deployment) (Hd : d.WellFormed) (hlegacy : d.NoMaint) {lm : lease.Mode} {wt : Bool} (hlm : lmOf d = lm)
    (σs σc σn : List state) (Hp : BootPremises d σs σc σn) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") (hhost : netutil.GetDefaultHost.law) :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
    ∀ (I : NetProtoGS → List LogEntry → ClusterNames → Nat → Robust.MemberDiskI etcdDistGF),
    (∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat), c.γk.cret = cretOf d →
      (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
      Robust.MemberDiskI.StartOk c d boot d.cfg.auth lm →
      Robust.MemberDiskI.Laws (I π boot c i) c d boot i d.cfg.auth lm (wt := wt) (stop := d.mayStopAt i)) →
    -- (#102 item 6, 2026-12-24) a member whose program may stop it has a lent start
    (∀ i, d.mayStopAt i = true → wt = false) →
    (∀ [π : NetProtoGS] (L : GooseLocalGS etcdDistGF),
      Serve_dist.specAtMode (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) d.cfg.auth lm) →
    (∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) →
    -- (mainarm, 2026-12-28) each member's other arm, etcd's own main (`EtcdMainArm.lean`), at the laws' premises
    (∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat), c.γk.cret = cretOf d →
      (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
      Robust.MemberDiskI.StartOk c d boot d.cfg.auth lm →
      Robust.EtcdMainArm (I π boot c i) c d (d.withClientPlan d) boot i none (memberAddrD c d i)) →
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
          [∗list] j ↦ _m ∈ clients d σc ++ nodeMachines d σn, Ps j := by
  intro G hb I hLaws hw hServe hCL hEM
  have Hdisc : d.discovery = [] := by obtain ⟨_, h, _⟩ := Hp; exact h
  iintro Hs
  imod netProto_alloc ⊤ with ⟨%π, #Hreg⟩
  iapply (etcdBootCMode_R_retention d Hd hlegacy hlm σs σc σn Hp.at Hfips Hmux hhost hb I (fun {π} => hLaws) hw (fun {π} => hServe) hCL
    (fun {π} bl c i h1 h2 h3 => Robust.MemberArms.ofDirect Hdisc (hEM bl c i h1 h2 h3))) $$ Hreg [] Hs
  iapply discAt_none Hdisc

/-- The auth-off specialization uses the original canonical server proof. -/
theorem etcdBootCOff_R_retention [HasExt reflectExt] [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    {wt : Bool} (d : Deployment) (Hd : d.WellFormed) (hlegacy : d.NoMaint) (Hcls : d.cfg.auth = false ∧ lmOf d = .none)
    (σs σc σn : List state) (Hp : BootPremises d σs σc σn) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") (hhost : netutil.GetDefaultHost.law) :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
    ∀ (I : NetProtoGS → List LogEntry → ClusterNames → Nat → Robust.MemberDiskI etcdDistGF),
    (∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat), c.γk.cret = cretOf d →
      Robust.MemberDiskI.StartOk c d boot →
      Robust.MemberDiskI.Laws (I π boot c i) c d boot i (wt := wt) (stop := d.mayStopAt i)) →
    -- (#102 item 6, 2026-12-24) a member whose program may stop it has a lent start
    (∀ i, d.mayStopAt i = true → wt = false) →
    (∀ [π : NetProtoGS] (L : GooseLocalGS etcdDistGF),
      Serve_dist.specCanonOffNone (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) →
    -- (#99 boot9) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds`
    (∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) →
    -- (mainarm) each member's other arm, etcd's own main (`EtcdMainArm.lean`)
    (∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat), c.γk.cret = cretOf d →
      Robust.MemberDiskI.StartOk c d boot →
      Robust.EtcdMainArm (I π boot c i) c d (d.withClientPlan d) boot i none (memberAddrD c d i)) →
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
          [∗list] j ↦ _m ∈ clients d σc ++ nodeMachines d σn, Ps j := by
  intro G hb I hLaws hw hServe hCL hEM
  apply etcdBootCMode_R_direct d Hd hlegacy Hcls.2 σs σc σn Hp Hfips Hmux hhost hb I
  · rw [Hcls.1]; intro π bl c i hcret _; simpa only [Hcls.1] using hLaws bl c i hcret
  · exact hw
  · rw [Hcls.1]; intro π L; exact Serve_dist.offNone_of_canon (hG := ⟨G, atCtx L⟩) (hServe L)
  · exact hCL
  · rw [Hcls.1]; intro π bl c i hcret _; simpa only [Hcls.1] using hEM bl c i hcret

/-- **A over the interface** (theorem A, `etcdBootCOff_holds`, restated): `EtcdBootCAt`'s body for the first class,
for every family `I` of member-disk interfaces (per protocol registry, bootstrap log, names and member) whose laws
hold (`hLaws`), and the canonical dist `Serve` (`hServe`, as A's). In place of A's `hF0e`, `hR`, `hNSF`, `hNSC`,
`hCrashC`, `hBK` (and the backend keeps `bkImage.KeepB`/`KeepBc`): the interface's laws (1)-(5); each member's `Pc`
is `memberPcRD`. -/
theorem etcdBootCOff_R [HasExt reflectExt] [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]
    {wt : Bool} (d : Deployment) (Hd : d.WellFormed) (hlegacy : d.NoMaint) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (σs σc σn : List state) (Hp : BootPremises d σs σc σn) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") (hhost : netutil.GetDefaultHost.law) :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF], receiptBound etcdDistGF ≤ etcdSteps →
    ∀ (I : NetProtoGS → List LogEntry → ClusterNames → Nat → Robust.MemberDiskI etcdDistGF),
    (∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat), Robust.MemberDiskI.StartOk c d boot →
      Robust.MemberDiskI.Laws (I π boot c i) c d boot i (wt := wt) (stop := d.mayStopAt i)) →
    -- (#102 item 6, 2026-12-24) a member whose program may stop it has a lent start
    (∀ i, d.mayStopAt i = true → wt = false) →
    (∀ [π : NetProtoGS] (L : GooseLocalGS etcdDistGF),
      Serve_dist.specCanonOffNone (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) →
    -- (#99 boot9) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds`
    (∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) →
    -- (mainarm) each member's other arm, etcd's own main (`EtcdMainArm.lean`)
    (∀ [π : NetProtoGS] (boot : List LogEntry) (c : ClusterNames) (i : Nat), Robust.MemberDiskI.StartOk c d boot →
      Robust.EtcdMainArm (I π boot c i) c d (d.withClientPlan d) boot i none (memberAddrD c d i)) →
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
          [∗list] j ↦ _m ∈ clients d σc ++ nodeMachines d σn, Ps j := by
  intro G hb I hLaws hw hServe hCL hEM
  exact etcdBootCOff_R_retention d Hd hlegacy ⟨Hcls.1, Hcls.2.1⟩ σs σc σn Hp Hfips Hmux hhost hb I
    (fun boot c i _ => hLaws boot c i) hw hServe hCL (fun boot c i _ => hEM boot c i)

end crash

end etcd_dist
end EtcdGrove
end Perennial

end

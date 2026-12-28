/- Lean-first (no Rocq counterpart).

# `etcd/dist`: every machine's boot on a malformed deployment

`etcdBootNCBad_holds`: `EtcdBootNCBad` (`BootSkel.lean`), each machine's boot program safe from
`True` when `¬ d.WellFormed`; `etcdBootCBad_holds`: its crash form `EtcdBootCBad` (`BootSkel.lean`), each
member's program safe in every generation from that generation's empty package state
(`crashBootBad_of_wp`). Every program initializes its package (`server` or `client`: the machine's
prometheus registration rights allocated here, from no package initialized), evaluates the deployment's
literal (`wp_deploymentLit`), calls its entry point (`server.MainDeployment`, `client.Orchestrator`,
`client.NodeDeployment`), which calls `deployment.WellFormed` first and returns at once on its non-nil
error: `WellFormed.spec` returns `nil` only for a well-formed deployment.

**Hypotheses** (no axiom):
* none since ctx-leaf-fix (2026-11-25): `Hctx` (`ContextReadErrs` at every ghost state) became the
  theorem `ContextReadErrs.errs`, which the packages' initializers use.
The deployment check is `deployment`'s linked `wp_WellFormed` (`deployment/Link.lean`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootSkel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentLit
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.InitLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.PkgTable
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.InitLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.PkgTable
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Adequacy
public import Proof.go_uber_org.zap.NewNop
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.HostLaw

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic go_etcd_io.raft.v3 Net
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section clockGen
variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue etcdNetExtsC_hasReflect etcdNetExtsC_hasClock
  etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall etcdFsSemOk GooseGlobalGS.gooseInvGS

/-- The registering packages' IDs can have their rights (`server`'s; decided by the kernel). -/
theorem server_regQsOk : prometheus.regQsOk server.regQs :=
  prometheus.regQsOk_of_keys _ _ rfl (by decide +kernel) (by decide +kernel)

/-- The registering packages' IDs can have their rights (`client`'s; decided by the kernel). -/
theorem client_regQsOk : prometheus.regQsOk client.regQs :=
  prometheus.regQsOk_of_keys _ _ rfl (by decide +kernel) (by decide +kernel)

/-- A machine of the deployment runs one of the three programs. -/
theorem machines_prog [GoGlobalContext] [GoSemanticsFunctions] {d : Deployment}
    {σs σc σn : List state} {i : Nat} {m : Expr × state}
    (h : (machines d σs σc σn)[i]? = some m) :
    (∃ k σ, m = (serverProg d k, σ)) ∨ (∃ j σ, m = (clientProg d j, σ)) ∨
      (∃ n σ, m = (nodeProg d n, σ)) := by
  have hm : m ∈ machines d σs σc σn := List.mem_of_getElem? h
  simp only [machines, servers, clients, nodeMachines, List.mem_append, List.mem_mapIdx] at hm
  rcases hm with (⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨n, hn, rfl⟩
  · exact .inl ⟨k, _, rfl⟩
  · exact .inr (.inl ⟨j, _, rfl⟩)
  · exact .inr (.inr ⟨n, _, rfl⟩)

-- Finish a program after the deployment's check failed (`WellFormed`'s error `hne` not `nil`).
set_option hygiene false in
local macro "bad_finish" hne:ident : tactic => `(tactic|
  repeat' (first
    | (ipureintro; rfl)
    | (wp_if_destruct <;> try (exfalso; exact $hne (by simpa using Hif)))
    | (wp_func_call; wp_call)
    | wp_auto))

section boot
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]

/-- The WP of `serverBootBad`, from no package initialized and the main thread's token, under any ghost state over
the statement's local context (no file or network resource: the program returns before using one). -/
theorem serverBadWp [srv_sem : server.Assumptions]
    (d : Deployment) (Hd : ¬ d.WellFormed) (Hfips : crypto.fips140.GodebugFips140Off) (k : Nat)
    [G : GooseGlobalGS .hasLC etcdDistGF] (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (hE : Fs.fsEnv (L := L) go!"GRPC_BINARY_LOG_FILTER" = go!"") (hhost : netutil.GetDefaultHost.law) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
    (⊢ ownGoState (hG := L.goose_go_stateGS) ∅ -∗ threadTok ={⊤}=∗
      WP (serverProg d k) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }}) := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  try simp only at hL
  subst hL
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lc, nh, gs, th, cr⟩⟩
  haveI := etcdFsSemOk
  iintro Hgs Htok
  imod (prometheus.regKeys_alloc (GF := etcdDistGF) server.regQs server_regQsOk) with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS etcdDistGF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := etcdDistGF) server.regQs $$ Hregs
  ihave Hown := ownInitializing_of_empty (server.getIsPkgInit (GF := etcdDistGF)) $$ Hgs
  imodintro
  unfold serverProg
  wp_apply (server.wp_initialize' Hfips hE hhost _ server.getIsPkgInit_wf) $$ [Hown Hns] as ⟨-, #Hpkg⟩
  · iframe
  wp_bind (deploymentLit d)
  iapply wp_deploymentLit
  iintro %v #Hrepr
  -- `MainDeployment(d, i)`
  wp_func_call
  wp_call
  try wp_auto
  wp_apply zap.NewNop.wp_proof as %lg -
  try wp_auto
  -- `MainDeploymentLogger(d, i, lg)`
  wp_func_call
  wp_call
  try wp_auto
  wp_apply (wp_WellFormed v d Hfips) $$ [Hrepr] as %err %Herr
  · iframe #
  have hne : err ≠ interface.nil := fun h => Hd (Herr h)
  cases err with
  | nil => exact absurd rfl hne
  | ok i =>
    bad_finish hne

/-- **A member's machine on a malformed deployment** (see the file header). -/
theorem serverBootBad [srv_sem : server.Assumptions]
    (d : Deployment) (Hd : ¬ d.WellFormed) (Hfips : crypto.fips140.GodebugFips140Off) (k : Nat)
    (σ : state) (Hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"") [G : GooseGlobalGS .hasLC etcdDistGF]
    (hhost : netutil.GetDefaultHost.law) :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps (serverProg d k) σ (iprop(True) : IProp etcdDistGF) := by
  intro hG hGG hL hlo hrb hT
  obtain ⟨G', L⟩ := hG
  simp only at hGG
  subst hGG
  iintro - Hls Hgs Htok
  icases Net.localStart_fsEnv σ.world $$ Hls with ⟨%hE, -⟩
  iapply serverBadWp d Hd Hfips k L hL ((congrFun hE _).trans Hbl) hhost $$ Hgs Htok

/-- The WP of `clientBootBad`, from no package initialized and the main thread's token, under any ghost state over
the statement's local context (no file or network resource: the program returns before using one). -/
theorem clientBadWp (hhost : netutil.GetDefaultHost.law) [cl_sem : client.Assumptions]
    (d : Deployment) (Hd : ¬ d.WellFormed) (Hfips : crypto.fips140.GodebugFips140Off) (j : Nat)
    [G : GooseGlobalGS .hasLC etcdDistGF] (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (hE : Fs.fsEnv (L := L) go!"GRPC_BINARY_LOG_FILTER" = go!"") :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
    (⊢ ownGoState (hG := L.goose_go_stateGS) ∅ -∗ threadTok ={⊤}=∗
      WP (clientProg d j) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }}) := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  try simp only at hL
  subst hL
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lc, nh, gs, th, cr⟩⟩
  haveI := etcdFsSemOk
  iintro Hgs Htok
  imod (prometheus.regKeys_alloc (GF := etcdDistGF) client.regQs client_regQsOk) with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS etcdDistGF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := etcdDistGF) client.regQs $$ Hregs
  ihave Hown := ownInitializing_of_empty (client.getIsPkgInit (GF := etcdDistGF)) $$ Hgs
  imodintro
  unfold clientProg
  wp_apply (client.wp_initialize' Hfips hE hhost _ client.getIsPkgInit_wf) $$ [Hown Hns] as ⟨-, #Hpkg⟩
  · iframe
  wp_bind (deploymentLit d)
  iapply wp_deploymentLit
  iintro %v #Hrepr
  -- `Orchestrator(d, j)`
  wp_func_call
  wp_call
  try wp_auto
  -- `MainDeployment(d, j, func() {})`
  wp_func_call
  wp_call
  try wp_func_lits
  try wp_auto
  wp_apply (wp_WellFormed v d Hfips) $$ [Hrepr] as %err %Herr
  · iframe #
  have hne : err ≠ interface.nil := fun h => Hd (Herr h)
  cases err with
  | nil => exact absurd rfl hne
  | ok i =>
    bad_finish hne

/-- **A workload's orchestrator machine on a malformed deployment** (see the file header). -/
theorem clientBootBad (hhost : netutil.GetDefaultHost.law) [cl_sem : client.Assumptions]
    (d : Deployment) (Hd : ¬ d.WellFormed) (Hfips : crypto.fips140.GodebugFips140Off) (j : Nat)
    (σ : state) (Hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"") [G : GooseGlobalGS .hasLC etcdDistGF] :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps (clientProg d j) σ (iprop(True) : IProp etcdDistGF) := by
  intro hG hGG hL hlo hrb hT
  obtain ⟨G', L⟩ := hG
  simp only at hGG
  subst hGG
  iintro - Hls Hgs Htok
  icases Net.localStart_fsEnv σ.world $$ Hls with ⟨%hE, -⟩
  iapply clientBadWp hhost d Hd Hfips j L hL ((congrFun hE _).trans Hbl) $$ Hgs Htok

/-- The WP of `nodeBootBad`, from no package initialized and the main thread's token, under any ghost state over
the statement's local context (no file or network resource: the program returns before using one). -/
theorem nodeBadWp (hhost : netutil.GetDefaultHost.law) [cl_sem : client.Assumptions]
    (d : Deployment) (Hd : ¬ d.WellFormed) (Hfips : crypto.fips140.GodebugFips140Off) (n : Nat)
    [G : GooseGlobalGS .hasLC etcdDistGF] (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (hE : Fs.fsEnv (L := L) go!"GRPC_BINARY_LOG_FILTER" = go!"") :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
    (⊢ ownGoState (hG := L.goose_go_stateGS) ∅ -∗ threadTok ={⊤}=∗
      WP (nodeProg d n) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }}) := by
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  try simp only at hL
  subst hL
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lc, nh, gs, th, cr⟩⟩
  haveI := etcdFsSemOk
  iintro Hgs Htok
  imod (prometheus.regKeys_alloc (GF := etcdDistGF) client.regQs client_regQsOk) with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS etcdDistGF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := etcdDistGF) client.regQs $$ Hregs
  ihave Hown := ownInitializing_of_empty (client.getIsPkgInit (GF := etcdDistGF)) $$ Hgs
  imodintro
  unfold nodeProg
  wp_apply (client.wp_initialize' Hfips hE hhost _ client.getIsPkgInit_wf) $$ [Hown Hns] as ⟨-, #Hpkg⟩
  · iframe
  wp_bind (deploymentLit d)
  iapply wp_deploymentLit
  iintro %v #Hrepr
  -- `NodeDeployment(d, n)`
  wp_func_call
  wp_call
  wp_auto
  wp_apply (wp_WellFormed v d Hfips) $$ [Hrepr] as %err %Herr
  · iframe #
  have hne : err ≠ interface.nil := fun h => Hd (Herr h)
  cases err with
  | nil => exact absurd rfl hne
  | ok i =>
    bad_finish hne

/-- **A client machine on a malformed deployment** (see the file header). -/
theorem nodeBootBad (hhost : netutil.GetDefaultHost.law) [cl_sem : client.Assumptions]
    (d : Deployment) (Hd : ¬ d.WellFormed) (Hfips : crypto.fips140.GodebugFips140Off) (n : Nat)
    (σ : state) (Hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"") [G : GooseGlobalGS .hasLC etcdDistGF] :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps (nodeProg d n) σ (iprop(True) : IProp etcdDistGF) := by
  intro hG hGG hL hlo hrb hT
  obtain ⟨G', L⟩ := hG
  simp only at hGG
  subst hGG
  iintro - Hls Hgs Htok
  icases Net.localStart_fsEnv σ.world $$ Hls with ⟨%hE, -⟩
  iapply nodeBadWp hhost d Hd Hfips n L hL ((congrFun hE _).trans Hbl) $$ Hgs Htok

end boot

/-- **`EtcdBootNCBad`**: on a malformed deployment every machine's boot program is safe from `True`
(`serverBootBad`, `clientBootBad`, `nodeBootBad`). -/
theorem etcdBootNCBad_holds (hhost : netutil.GetDefaultHost.law) :
    EtcdBootNCBad := by
  intro _ lctx _ _ _ d Hd σs σc σn Hfips Hbl _ hb i m hm
  have hbl := Hbl m.2 (machines_env (List.mem_of_getElem? hm))
  rcases machines_prog hm with ⟨k, σ, rfl⟩ | ⟨j, σ, rfl⟩ | ⟨n, σ, rfl⟩
  · exact serverBootBad d Hd Hfips k σ hbl hhost
  · exact clientBootBad hhost d Hd Hfips j σ hbl
  · exact nodeBootBad hhost d Hd Hfips n σ hbl

/-! ## The crash form: `EtcdBootCBad` -/

/-- A member's generations on a malformed deployment (`Net.CrashBootWpGT`): from the generation's empty
package state (`emptyPkgs`), its program's WP (`H`, as `serverBadWp`), and after a crash the next
generation's empty package state, which the crash gives. -/
theorem crashBootBad_of_wp [GoGlobalContext] [lctx : GoLocalContext] [go.Semantics] (e : Expr)
    (env : GoString → GoString) [G : GooseGlobalGS .hasLC etcdDistGF]
    (H : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx → (Fs.gooseOsGS (L := L)).env = env →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
      (⊢ ownGoState (hG := L.goose_go_stateGS) ∅ -∗ threadTok ={⊤}=∗
        WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }})) :
    letI := etcdNetExtsCrashInterpD4b
    Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps e
      env emptyPkgs := by
  intro L hL hE hlo hrb hT
  iintro Hgs Htok
  iunfold emptyPkgs at Hgs
  imod H L hL hE $$ Hgs Htok with Hwp
  imodintro
  isplitl [Hwp]
  · iexact Hwp
  · iintro %L' %V' - - - - Hgs' -
    imodintro
    iunfold emptyPkgs
    iexact Hgs'

/-- **`EtcdBootCBad`**: on a malformed deployment every member's program, in every generation, and every
stable machine's program checks the deployment and returns (`serverBadWp`, `clientBadWp`, `nodeBadWp`;
the stable machines by `etcdBootNCBad_holds`'s lemmas). -/
theorem etcdBootCBad_holds (hhost : netutil.GetDefaultHost.law) :
    EtcdBootCBad := by
  intro _ lctx _ _ _ _ _ _ _ d Hd σs σc σn Hfips Hbl _ hb
  refine ⟨fun i m hm => ?_, fun j m hm => ?_⟩
  · simp only [servers, List.getElem?_mapIdx] at hm
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hm
    have hbl := Hbl σ (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? hσ)))
    exact crashBootBad_of_wp _ _ (fun L hL hE => serverBadWp d Hd Hfips i L hL ((congrFun hE _).trans hbl) hhost)
  · have hm' : m ∈ clients d σc ++ nodeMachines d σn := List.mem_of_getElem? hm
    have hbl := Hbl m.2 (machines_env (by
      simp only [machines, List.append_assoc, List.mem_append] at hm' ⊢; exact Or.inr hm'))
    simp only [clients, nodeMachines, List.mem_append, List.mem_mapIdx] at hm'
    rcases hm' with ⟨j, hj, rfl⟩ | ⟨n, hn, rfl⟩
    · exact clientBootBad hhost d Hd Hfips j _ hbl
    · exact nodeBootBad hhost d Hd Hfips n _ hbl

end clockGen

section today
attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue etcdNetExts_hasReflect etcdNetExts_hasClock
  etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall etcdFsSemOk GooseGlobalGS.gooseInvGS

/-- **`etcd_safe` from the well-formed deployment's boot WPs alone**: the skeleton `etcd_safe_of_boot`
with its malformed-deployment hypothesis discharged by `etcdBootCBad_holds`. Left: `EtcdBootC`. -/
theorem etcd_safe_of_bootWF
    (HS : EtcdBootC) (hhost : netutil.GetDefaultHost.law) : etcd_robust.direct :=
  etcd_safe_of_boot HS (etcdBootCBad_holds hhost)

end today

section today
attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue etcdNetExts_hasReflect etcdNetExts_hasClock
  etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall etcdFsSemOk GooseGlobalGS.gooseInvGS

/-- **`etcd_safe_nocrash` from the well-formed deployment's boot WPs alone**: the skeleton
`etcd_safe_nocrash_of_boot` with its malformed-deployment hypothesis discharged by
`etcdBootNCBad_holds`. Left: `EtcdBootNC`. -/
theorem etcd_safe_nocrash_of_bootWF
    (HS : EtcdBootNC) (hhost : netutil.GetDefaultHost.law) : etcd_robust_nocrash.direct :=
  etcd_safe_nocrash_of_boot HS (etcdBootNCBad_holds hhost)

end today

end etcd_dist
end EtcdGrove
end Perennial

end

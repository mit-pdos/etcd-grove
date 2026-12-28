/- The two programs a discovery service adds (`TopLevelDefs.lean`: `discoveryProg`, `discoverySizeProg`) on a malformed deployment: both
check it and return, as the other machines' (`BootBad.lean`). Lean-first (no Rocq counterpart). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootBad

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk GooseGlobalGS.gooseInvGS

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]

/-- A member of the discovery service on a malformed deployment, from no package initialized. -/
theorem discoveryBadWp [srv_sem : server.Assumptions]
    (d : Deployment) (Hd : ¬ d.WellFormed) (Hfips : crypto.fips140.GodebugFips140Off) (k : Nat)
    [G : GooseGlobalGS .hasLC etcdDistGF] (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (hE : Fs.fsEnv (L := L) go!"GRPC_BINARY_LOG_FILTER" = go!"") (hhost : netutil.GetDefaultHost.law) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
    (⊢ ownGoState (hG := L.goose_go_stateGS) ∅ -∗ threadTok ={⊤}=∗
      WP (discoveryProg d k) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }}) := by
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
  unfold discoveryProg
  wp_apply (server.wp_initialize' Hfips hE hhost _ server.getIsPkgInit_wf) $$ [Hown Hns] as ⟨-, #Hpkg⟩
  · iframe
  wp_bind (deploymentLit d)
  iapply wp_deploymentLit
  iintro %v #Hrepr
  -- `MainDiscovery(d, i)`
  wp_func_call
  wp_call
  try wp_auto
  wp_apply zap.NewNop.wp_proof as %lg -
  try wp_auto
  -- `MainDiscoveryLogger(d, i, lg)`
  wp_func_call
  wp_call
  try wp_auto
  wp_apply (wp_WellFormed v d Hfips) $$ [Hrepr] as %err %Herr
  · iframe #
  cases err with
  | nil => exact absurd (Herr rfl) Hd
  | ok i => wp_auto; ipureintro; rfl

/-- The machine that prepares the discovery service on a malformed deployment, from no package initialized. -/
theorem discoverySizeBadWp [cl_sem : client.Assumptions]
    (d : Deployment) (Hd : ¬ d.WellFormed) (Hfips : crypto.fips140.GodebugFips140Off)
    [G : GooseGlobalGS .hasLC etcdDistGF] (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (hE : Fs.fsEnv (L := L) go!"GRPC_BINARY_LOG_FILTER" = go!"") :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
    (⊢ ownGoState (hG := L.goose_go_stateGS) ∅ -∗ threadTok ={⊤}=∗
      WP (discoverySizeProg d) @ Stuckness.NotStuck; ⊤ {{ v, ⌜v = #()⌝ }}) := by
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
  unfold discoverySizeProg
  wp_apply (client.wp_initialize' Hfips hE _ client.getIsPkgInit_wf) $$ [Hown Hns] as ⟨-, #Hpkg⟩
  · iframe
  wp_bind (deploymentLit d)
  iapply wp_deploymentLit
  iintro %v #Hrepr
  wp_func_call
  wp_call
  try wp_auto
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply (wp_WellFormed v d Hfips) $$ [Hrepr] as %err %Herr
  · iframe #
  cases err with
  | nil => exact absurd (Herr rfl) Hd
  | ok i => wp_auto; ipureintro; rfl

theorem discoverySizeBootBad [cl_sem : client.Assumptions]
    (d : Deployment) (Hd : ¬ d.WellFormed) (Hfips : crypto.fips140.GodebugFips140Off)
    (σ : state) (Hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"") [G : GooseGlobalGS .hasLC etcdDistGF] :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps (discoverySizeProg d) σ (iprop(True) : IProp etcdDistGF) := by
  intro hG hGG hL hlo hrb hT
  obtain ⟨G', L⟩ := hG
  simp only at hGG
  subst hGG
  iintro - Hls Hgs Htok
  icases Net.localStart_fsEnv σ.world $$ Hls with ⟨%hE, -⟩
  iapply discoverySizeBadWp d Hd Hfips L hL ((congrFun hE _).trans Hbl) $$ Hgs Htok

end etcd_dist
end EtcdGrove
end Perennial

end

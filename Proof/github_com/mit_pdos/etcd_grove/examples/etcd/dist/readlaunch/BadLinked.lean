/- Both entry points reject a malformed deployment before using any
   network or workload resources, even for an out-of-range node index. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.ServeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootBad

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.readlaunch
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Net etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

-- Both programs initialize the package, build the deployment literal and
-- return immediately when WellFormed reports an error.
set_option hygiene false in
local macro "reject_bad_launch" : tactic => `(tactic| (
  intro hG hGG hL hlo hrb hT
  obtain ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩ := hG
  simp only at hGG hL
  subst hGG hL
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩
  iintro - Hls Hgs Htok
  icases Net.localStart_fsEnv σ.world $$ Hls with ⟨%hE, -⟩
  icases (threadTok_level0 (GF := etcdDistGF)).1 $$ Htok with ⟨Hlt, -⟩
  imod (prometheus.regKeys_alloc (GF := etcdDistGF) regQs regOk) with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS etcdDistGF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := etcdDistGF) regQs $$ Hregs
  ihave Hown := ownInitializing_of_empty (getIsPkgInit (GF := etcdDistGF)) $$ Hgs
  imodintro
  wp_apply (wp_initialize' Hfips ((congrFun hE _).trans Hbl) hhost _ getIsPkgInit_wf) $$ [Hown Hns] as ⟨-, #Hpkg⟩
  · iframe
  wp_bind (deploymentLit d)
  iapply wp_deploymentLit
  iintro %v #Hrepr
  wp_func_call
  wp_call
  wp_auto
  wp_apply (wp_WellFormed v d Hfips) as %err %Herr
  · iframe #
  cases err with
  | ok i => wp_auto; ipureintro; rfl
  | nil => exact absurd (Herr rfl) Hd))

set_option maxHeartbeats 2400000 in
theorem Node.wp_proofBad (hhost : netutil.GetDefaultHost.law) [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.Assumptions]
    (d : Deployment) (Hd : ¬ d.WellFormed) (n : Nat) (p : GoString)
    (Hfips : crypto.fips140.GodebugFips140Off) (σ : state)
    (Hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    [G : GooseGlobalGS .hasLC etcdDistGF] :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps (nodeProg d n p) σ
      (iprop(True) : IProp etcdDistGF) := by
  unfold nodeProg
  reject_bad_launch

set_option maxHeartbeats 2400000 in
theorem Serve.wp_proofBad (hhost : netutil.GetDefaultHost.law) [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.Assumptions]
    (d : Deployment) (Hd : ¬ d.WellFormed) (p : GoString)
    (Hfips : crypto.fips140.GodebugFips140Off) (σ : state)
    (Hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    [G : GooseGlobalGS .hasLC etcdDistGF] :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps (serveProg d p) σ
      (iprop(True) : IProp etcdDistGF) := by
  unfold serveProg
  reject_bad_launch

theorem stableBootBad (hhost : netutil.GetDefaultHost.law) [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.Assumptions]
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment) (Hd : ¬ d.WellFormed) (p : GoString) (count : Nat)
    (σc σn : List state) (σp : state) (Hfips : crypto.fips140.GodebugFips140Off)
    (Hbl : ∀ σ ∈ σc ++ σn, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hbp : (extLocal Fs.fsExt σp.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    [G : GooseGlobalGS .hasLC etcdDistGF]
    (j : Nat) (m : Expr × state) (hm : (stable d p count σc σn σp)[j]? = some m) :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (iprop(True) : IProp etcdDistGF) := by
  have h := List.mem_of_getElem? hm
  simp only [stable, clients, List.mem_append, List.mem_mapIdx, List.mem_singleton] at h
  rcases h with (⟨i, hi, rfl⟩ | ⟨n, hn, rfl⟩) | rfl
  · exact clientBootBad hhost d Hd Hfips i _ (Hbl _ (List.mem_append_left _ (List.getElem_mem hi)))
  · have hbl := Hbl _ (List.mem_append_right _ (List.getElem_mem hn))
    change DistBootWpSLT _ _ _ (routedProg d p count n) _ _
    unfold routedProg
    split
    · split
      · exact Node.wp_proofBad hhost d Hd n p Hfips _ hbl
      · exact nodeBootBad hhost d Hd Hfips n _ hbl
    · exact nodeBootBad hhost d Hd Hfips n _ hbl
  · exact Serve.wp_proofBad hhost d Hd p Hfips σp Hbp

end Perennial.EtcdGrove.readlaunch

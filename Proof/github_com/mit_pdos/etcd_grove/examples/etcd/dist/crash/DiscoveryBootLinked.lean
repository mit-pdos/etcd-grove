/-
**The discovery service's KV and the machine that writes the cluster's size, at a well-formed deployment** (discovery, 2026-12-28):
the invariant of the service's KV from its start state (`discTable_start`), the size machine's share from it (`discSizeShare_of`), and that
machine's boot (`discoverySizeBoot`, the counterpart of `DiscoveryBadLinked.lean`'s `discoverySizeBootBad`). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DiscoveryKV
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.Start
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.DiscoverySizeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintClientBootLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.DiscoveryBadLinked

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist etcd_dist_client

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk GooseGlobalGS.gooseInvGS

/-- **The boot state is written from any table** (nothing is written). -/
theorem disc.bootSt_stW (W : List (GoString × GoString)) (γk : KVNames) (hlog : γk.log0 = [[], []]) (ps : List w64) (bl : List EntryM)
    (hb : srvBootLogOk ps bl) : disc.StW W (kvModelSt γk (bootEntries bl)) := by
  have h : kvModel γk (bootEntries bl) = [[], []] := by
    rw [kvModel_bootE _ ps bl hb, hlog]
  have e : kvModelSt γk (bootEntries bl) = kvStateOf [[], []] (kvModelSt γk (bootEntries bl)).leases := by
    have e' : kvModelSt γk (bootEntries bl) = kvStateOf (kvModel γk (bootEntries bl)) (kvModelSt γk (bootEntries bl)).leases := rfl
    exact e'.trans (congrArg (fun l => kvStateOf l (kvModelSt γk (bootEntries bl)).leases) h)
  rw [e]
  exact disc.StW.of_log ⟨rfl, fun cs hcs => Or.inl (by simpa using hcs)⟩ _

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [cl_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- The size machine's share, from the service's addresses and its KV's invariant. -/
theorem discSizeShare_of (d : Deployment) (Hd : d.WellFormed) (hdisc : d.discovery ≠ []) [G : GooseGlobalGS .hasLC etcdDistGF]
    [π : NetProtoGS] (L : GooseLocalGS etcdDistGF) (Γ : DistView) (hΓ : Γ.auth = false) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    (⊢ membersAt (Gg := G) (d.discovery.map Member.client) Γ -∗ disc.kvTable (GF := etcdDistGF) Γ.kv (disc.table d) -∗
      discSizeShare (GF := etcdDistGF) d) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hm #Ht
  iunfold discSizeShare
  iexists Γ
  isplitl []
  · iapply (kvViewAt_of_callers (hG := ⟨G, atCtx L⟩) Γ hΓ (d.discovery.map Member.client))
    iExactEq Hm; rfl
  rw [← disc.sizeKey_eq (disc.nameOk_plain (Hd.2 hdisc).2.1)]
  iapply (disc.kvTable_sizeAU Γ.kv (disc.table d) _ _ (disc.size_mem d)) $$ Ht

/-- **What the discovery service's start gives the machines that use it** (persistent): its members' addresses serve etcd at a view `Γ`
with no auth, whose KV is written only from what the deployment writes there (`disc.table`). -/
def discStart [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (d : Deployment) : IProp etcdDistGF :=
  iprop(∃ Γ : DistView, ⌜Γ.auth = false⌝ ∗ membersAt (Gg := G) (d.discovery.map Member.client) Γ ∗
    disc.kvTable (GF := etcdDistGF) Γ.kv (disc.table d))

instance discStart_persistent [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (d : Deployment) :
    Persistent (discStart d) := by unfold discStart; infer_instance

/-- The size machine's share of the start. -/
def discSizeStart [G : GooseGlobalGS .hasLC etcdDistGF] (d : Deployment) : IProp etcdDistGF :=
  iprop(∃ π : NetProtoGS, discStart (π := π) d)

/-- **The machine that writes the cluster's size is safe.** -/
theorem discoverySizeBoot
    (d : Deployment) (Hd : d.WellFormed) (hdisc : d.discovery ≠ []) (Hfips : crypto.fips140.GodebugFips140Off)
    (σ : state) (Hbl : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"") [G : GooseGlobalGS .hasLC etcdDistGF] :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps (discoverySizeProg d) σ (discSizeStart d) := by
  intro hG hGG hL hlo hrb hT
  obtain ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩ := hG
  simp only at hGG hL
  subst hGG hL
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩
  haveI := etcdFsSemOk
  iintro Hshare Hls Hgs Htok
  iunfold discSizeStart at Hshare
  iunfold discStart at Hshare
  icases Hshare with ⟨%π, %Γ, %hΓ, #Hm, #Ht⟩
  icases Net.localStart_fsEnv σ.world $$ Hls with ⟨%hE, -⟩
  icases (threadTok_level0 (GF := etcdDistGF)).1 $$ Htok with ⟨Hlt, -⟩
  imod (prometheus.regKeys_alloc (GF := etcdDistGF) client.regQs client_regQsOk) with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS etcdDistGF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := etcdDistGF) client.regQs $$ Hregs
  ihave Hown := ownInitializing_of_empty (client.getIsPkgInit (GF := etcdDistGF)) $$ Hgs
  imodintro
  unfold discoverySizeProg
  wp_apply (client.wp_initialize' Hfips ((congrFun hE _).trans Hbl) _ client.getIsPkgInit_wf) $$ [Hown Hns] as ⟨-, #Hpkg⟩
  · iframe
  wp_bind (deploymentLit d)
  iapply wp_deploymentLit
  iintro %v #Hrepr
  wp_apply (wp_MainDiscoverySize (hG := hG) v d Hfips
    (etcd_putget_dist.wenv_nonempty mvcc.api.mvccApi_names_nonempty_law_holds) (by rw [hT]; unfold etcdThreads; omega)
    EtcdGrove.rpctypesEtcdError_asTarget) $$ [Hlt] as -
  · iframe Hlt Hrepr
    iframe #
    iintro -
    iapply (discSizeShare_of d Hd hdisc ⟨fl, lc, nh, gs, th, cr⟩ Γ hΓ) $$ Hm Ht
  ipureintro; rfl

/-- **The service's KV, from its start**: its invariant at the deployment's table. -/
theorem discTable_start (d : Deployment) (dboot : List LogEntry) (Hdbf : BootFacts d.discoveryService dboot)
    [G : GooseGlobalGS .hasLC etcdDistGF] (L : GooseLocalGS etcdDistGF) (γr : ServerRaftNames) (γk : KVNames)
    (hlog : γk.log0 = [[], []]) (W : List (GoString × GoString)) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    (⊢ kvInv (GF := etcdDistGF) γr γk -∗ etcdKV γk (kvModelSt γk (bootEntries (LogEntry.toEntries dboot 0))) ={⊤}=∗
      disc.kvTable γk W) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have Hbc : BootCore (distPs d.discoveryService) (distCtxs d.discoveryService) dboot := Hdbf
  exact disc.kvTable_alloc γr γk W _ (disc.bootSt_stW W γk hlog _ _ (srvBootLogOk_of_BootLog _ _ _ Hbc.boot))

end etcd_dist
end EtcdGrove
end Perennial

end

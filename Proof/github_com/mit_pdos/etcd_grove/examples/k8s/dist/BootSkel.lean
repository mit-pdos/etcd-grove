/- Lean-first (no Rocq counterpart).

# `k8s/dist`: the proof skeleton of `k8s_safe_nocrash` (K12 S8, `notes/k8s-dist-k12-scope.md`, remaining item 1)

Not closed: `k8s_safe_nocrash_of_boot` proves `k8s_robust_nocrash.spec` from two named hypotheses,
`K8sBootNC` (a well-formed deployment: the start update from its addresses unset to a share per machine,
each machine's boot program safe from its share) and `K8sBootNCBad` (a malformed one: each machine's boot
program safe from nothing), by the all-stable bridge over `etcdNetExts` with `Robust`'s thread bound
(`Net.robust_of_distBootILT`), as etcd-dist's `BootSkel.lean`: each boot program is safe at the thread
bound `etcdThreads` and every receipt bound up to `etcdSteps`. No axiom and no `sorry`.

The machines' shares are interpreted at the start's global ghost state only: a machine's boot WP
(`Net.DistBootWpSLT`) is proved for every `HeapGS` over that global state, with the machine's own local
ghost state (its heap, its thread tokens at `threadBound = etcdThreads`). So the share `Ps i` must not
mention a local ghost state fixed at the start (K12b-27, `notes/k8s-dist-k12-scope.md`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.TopLevelRobustness
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.DeploymentDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootSkel
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.EnvTransfer

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Robustness go_etcd_io.raft.v3 Net

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdNetExts_hasClock

/-- Every machine of a k8s deployment starts with its files as on disk. -/
theorem machines_fsInit [GoGlobalContext] [GoSemanticsFunctions] {d : Deployment} {σs σo σn : List state}
    {m : Expr × state}
    (Hσs : ∀ p ∈ d.cluster.members.zip σs, etcd_dist.ServerStart p.1 p.2)
    (Hσo : ∀ σ ∈ σo, etcd_dist.ClientStart σ) (Hσn : ∀ σ ∈ σn, etcd_dist.ClientStart σ)
    (Hl : σs.length = d.cluster.members.length)
    (hm : m ∈ machines d σs σo σn) : Fs.FsInit (extLocal Fs.fsExt m.2.world) := by
  simp only [machines, List.mem_append, List.mem_mapIdx] at hm
  rcases hm with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · have hi' : i < d.cluster.members.length := Hl ▸ hi
    exact (Hσs (d.cluster.members[i], σs[i]) (List.mem_iff_getElem.mpr
      ⟨i, by simp [List.length_zip]; omega, by simp [List.getElem_zip]⟩)).1
  · exact Hσo _ (List.getElem_mem hi)
  · exact Hσn _ (List.getElem_mem hi)

/-- The addresses of a well-formed k8s deployment (the members', the store's, the compactor's) are
distinct and valid. -/
theorem Deployment.WellFormed.addrs {d : Deployment} (Hd : d.WellFormed) :
    (d.memberAddrs ++ d.storeAddrs ++ d.compAddrs).Nodup ∧
      ∀ a ∈ d.memberAddrs ++ d.storeAddrs ++ d.compAddrs, Net.addrOk a = true := by
  refine ⟨Hd.2.2.2.2.2.2.2.2.2, fun a ha => ?_⟩
  rw [List.append_assoc, List.mem_append] at ha
  rcases ha with ha | ha
  · exact Hd.1.addrs.2 a (List.mem_append_left _ ha)
  · exact (Hd.2.2.2.2.2.2.2.2.1 a ha).2

/-- The statement's premises except the deployment's well-formedness, as one hypothesis's binders. -/
abbrev BootPremises [GoGlobalContext] [GoSemanticsFunctions] [lctx : GoLocalContext] (d : Deployment)
    (σs σo σn : List state) : Prop :=
  ∃ boot : List LogEntry, etcd_dist.BootFacts d.cluster boot ∧ etcd_dist.EtcdEnv d.cluster ∧
    (σs.length = d.cluster.members.length ∧ ∀ p ∈ d.cluster.members.zip σs, etcd_dist.ServerStart p.1 p.2) ∧
    (σo.length = orchCount ∧ ∀ σ ∈ σo, etcd_dist.ClientStart σ) ∧
    (σn.length = d.nodeCount ∧ ∀ σ ∈ σn, etcd_dist.ClientStart σ) ∧
    (∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"") ∧
    (∀ σ ∈ σs ++ σo ++ σn, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")

/-- **The machines' boot WPs, for a well-formed deployment** (see the file header): at
`k8s_robust_nocrash.spec`'s premises, the start update from the deployment's addresses unset to a share
per machine from which its boot program is safe. -/
def K8sBootNC : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [k8s_sem : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
    (d : Deployment) (_Hd : d.WellFormed) (σs σo σn : List state)
    (_Hp : BootPremises d σs σo σn)
    (_Hfips : crypto.fips140.GodebugFips140Off) (_Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1"),
    ∀ [GooseGlobalGS .hasLC etcd_dist.etcdDistGF], receiptBound etcd_dist.etcdDistGF ≤ etcd_dist.etcdSteps →
      ⊢ ([∗list] a ∈ d.memberAddrs ++ d.storeAddrs ++ d.compAddrs, Net.addrUnset a) ={⊤}=∗
        ∃ Ps : Nat → IProp etcd_dist.etcdDistGF,
          ⌜∀ (i : Nat) (m : Expr × state), (machines d σs σo σn)[i]? = some m →
            Net.DistBootWpSLT etcd_dist.etcdThreads 0 etcd_dist.etcdSteps m.1 m.2 (Ps i)⌝ ∗
          [∗list] i ↦ _m ∈ machines d σs σo σn, Ps i

/-- The members run the cluster without its discovery service (`serverProg`), well formed when the cluster is. -/
theorem _root_.Perennial.EtcdGrove.etcd_dist.Deployment.WellFormed.withoutDiscovery {d : etcd_dist.Deployment} (h : d.WellFormed) :
    d.withoutDiscovery.WellFormed := by
  obtain ⟨⟨t, he, hw⟩, -⟩ := h
  exact ⟨⟨t, he, hw⟩, fun hd => absurd rfl hd⟩

/-- The members' environment does not depend on the deployment. -/
theorem _root_.Perennial.EtcdGrove.etcd_dist.EtcdEnv.withoutDiscovery [ExtSemantics clockExt] {d : etcd_dist.Deployment}
    (h : etcd_dist.EtcdEnv d) : etcd_dist.EtcdEnv d.withoutDiscovery :=
  ⟨h.repliesFit, h.disk, h.leasePeers, trivial⟩

open Classical in
/-- The addresses a malformed deployment's start unsets: the cluster's when it is well-formed without its discovery
service, which its members do not use (they boot as in etcd-dist), none otherwise. -/
def badAddrs (d : Deployment) : List GoString :=
  if d.cluster.withoutDiscovery.WellFormed then d.cluster.addrs else []

theorem badAddrs_ok (d : Deployment) :
    (badAddrs d).Nodup ∧ ∀ a ∈ badAddrs d, Net.addrOk a = true := by
  unfold badAddrs
  split
  · next Hc => exact Hc.addrs
  · exact ⟨List.nodup_nil, by simp⟩

/-- **The machines' boot WPs, for a malformed deployment**: each machine's boot WP holds from `True` (the
k8s machines check the deployment first, Go's `dist.WellFormed`, and return; the members run etcd-dist's
member program on the cluster, which is safe from nothing when the cluster is malformed, and on a
well-formed cluster from a share that a start allocates: D7, `notes/k8s-dist-k12-scope.md`). The members'
start state premises are kept (`BootPremises`). -/
def K8sBootNCBad : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [k8s_sem : github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
    (d : Deployment) (_Hd : ¬ d.WellFormed) (σs σo σn : List state)
    (_Hp : BootPremises d σs σo σn)
    (_Hfips : crypto.fips140.GodebugFips140Off) (_Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1"),
    ∀ [GooseGlobalGS .hasLC etcd_dist.etcdDistGF], receiptBound etcd_dist.etcdDistGF ≤ etcd_dist.etcdSteps →
      ⊢ ([∗list] a ∈ badAddrs d, Net.addrUnset a) ={⊤}=∗
        ∃ Ps : Nat → IProp etcd_dist.etcdDistGF,
          ⌜∀ (i : Nat) (m : Expr × state), (machines d σs σo σn)[i]? = some m →
            Net.DistBootWpSLT etcd_dist.etcdThreads 0 etcd_dist.etcdSteps m.1 m.2 (Ps i)⌝ ∗
          [∗list] i ↦ _m ∈ machines d σs σo σn, Ps i

/-- **`k8s_safe_nocrash` from the machines' boot WPs** (see the file header), by the all-stable bridge
over `etcdNetExts` (`Net.robust_of_distBootILT`, at no receipt floor): on a well-formed deployment at its
addresses (distinct and valid by `WellFormed`); on a malformed one at `badAddrs d` (the cluster's when it
is well-formed: D7, the members boot as in etcd-dist); each machine's `FsInit`
from the statement's `ServerStart`/`ClientStart`, the network's start from `Robust`'s own initial states. -/
theorem k8s_safe_nocrash_of_boot (HS : K8sBootNC) (HB : K8sBootNCBad) :
    k8s_robust_nocrash.spec := by
  intro _ _ _ _ _ d boot Hbf Henv σs σo σn g Hσs Hσo Hσn HEnv Hbinlog Hfips Hmux
  refine etcdNetExts_robust_stall ?_
  have HI := etcdNetExts_initP g (machines d σs σo σn)
    (fun m hm => machines_fsInit Hσs.2 Hσo.2 Hσn.2 Hσs.1 hm)
  have Hp : BootPremises d σs σo σn := ⟨boot, Hbf, Henv, Hσs, Hσo, Hσn, HEnv, Hbinlog⟩
  intro hfresh hg hl
  have Hnet : (extGlobal Net.netExt g.globalWorld).init ∧
      ∀ m ∈ machines d σs σo σn, (extLocal Net.netExt m.2.world).init :=
    ⟨hg.2.2.1, fun m hm => (hl m (by simpa using hm)).2.2.1⟩
  by_cases Hd : d.WellFormed
  · exact Net.robust_of_distBootILT (GF := etcd_dist.etcdDistGF) _ (machines d σs σo σn) g
      etcd_dist.etcdThreads etcd_dist.etcdSteps 0 (Nat.zero_le _) HI
      (fun _ hb => HS d Hd σs σo σn Hp Hfips Hmux hb)
      ⟨Hd.addrs.1, Hd.addrs.2, Hnet.1, Hnet.2⟩ hfresh hg hl
  · exact Net.robust_of_distBootILT (GF := etcd_dist.etcdDistGF) (badAddrs d) (machines d σs σo σn) g
      etcd_dist.etcdThreads etcd_dist.etcdSteps 0 (Nat.zero_le _) HI
      (fun _ hb => HB d Hd σs σo σn Hp Hfips Hmux hb)
      ⟨(badAddrs_ok d).1, (badAddrs_ok d).2, Hnet.1, Hnet.2⟩ hfresh hg hl

end k8s_dist
end EtcdGrove
end Perennial

end

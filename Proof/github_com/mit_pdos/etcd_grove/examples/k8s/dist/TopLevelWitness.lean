/- Lean-first (no Rocq counterpart).

# `k8s/dist`: the distributed Kubernetes theorem's premises are satisfiable

`assumption_sat%` (`Robustness/AssumptionSat.lean`): the premises of `k8s_robust_nocrash.spec`
(`Spec/github_com/mit_pdos/etcd_grove/examples/k8s/dist/TopLevelRobustness.lean`) hold together with
`Robust`'s antecedents, at the deployment `witnessDeployment`: etcd-dist's witness cluster (the member
`putgetd` alone; its bootstrap log `etcd_dist.witnessDeployment_boot`), a store workload of two clients at one
API server and a compactor workload of one round. The start states are etcd-dist's (`serverStates`,
`clientStates`), every machine a fresh process in its extensions' initial state.

**Left out** (`etc/premise-witness-baseline.txt`, class `opaque`), as etcd-dist's: `Henv` (`EtcdEnv`, the
opaque environment propositions), `HEnv` (`EtcdVerifyOff`), `Hfips` (`GodebugFips140Off`) and `Hmux` (`httpmuxgo121`, #85 S4).

Checked by `etc/premise-witness.py`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.TopLevelRobustness
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.PremiseWitness

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Robustness

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall etcdNetExts_hasClock

/-- The witness deployment: etcd-dist's witness cluster, two store clients of ten operations at one API
server machine, the compactor's one round. -/
def witnessDeployment : Deployment where
  cluster := etcd_dist.witnessDeployment
  storeW := ⟨storeKind, W64 2, W64 10, W64 0, W64 0, W64 1, W64 0⟩
  compW := ⟨compactorKind, W64 0, W64 0, W64 0, W64 0, W64 0, W64 1⟩
  storeAddrs := [go!"10.78.1.1:2380", go!"10.78.1.1:2381"]
  compAddrs := [go!"10.78.2.1:2380", go!"10.78.2.2:2380", go!"10.78.2.3:2380", go!"10.78.2.4:2380",
    go!"10.78.2.5:2380"]

/-- Every machine of a deployment, at etcd-dist's start states, is a member's or a client's. -/
theorem machine_state [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions] (d : Deployment)
    (hn : ∀ m ∈ d.cluster.members, etcd_dist.typed.nameOk m.name = true) {m : Expr × state}
    (hm : m ∈ machines d (etcd_dist.serverStates d.cluster) (etcd_dist.clientStates orchCount)
      (etcd_dist.clientStates d.nodeCount)) :
    (∃ n, etcd_dist.typed.nameOk n = true ∧ m.2 = etcd_dist.memberState n) ∨ m.2 = etcd_dist.witnessClientσ := by
  simp only [machines, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · have := etcd_dist.mem_mapIdx_snd (g := Prod.snd) (fun _ _ => rfl) hm
    simp only [etcd_dist.serverStates, List.mem_map] at this
    obtain ⟨mm, hmm, he⟩ := this
    exact Or.inl ⟨mm.name, hn mm hmm, he.symm⟩
  · exact Or.inr (List.eq_of_mem_replicate (etcd_dist.mem_mapIdx_snd (g := Prod.snd) (fun _ _ => rfl) hm))
  · exact Or.inr (List.eq_of_mem_replicate (etcd_dist.mem_mapIdx_snd (g := Prod.snd) (fun _ _ => rfl) hm))

/-- **`Robust`'s antecedents, no machine crashing**. -/
theorem robustStart_nocrash [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions] (d : Deployment)
    (hn : ∀ m ∈ d.cluster.members, etcd_dist.typed.nameOk m.name = true) :
    RobustStart [] (machines d (etcd_dist.serverStates d.cluster) (etcd_dist.clientStates orchCount)
      (etcd_dist.clientStates d.nodeCount)) etcd_dist.initGlobal :=
  ⟨fun m hm => (etcd_dist.start_state (machine_state d hn (by simpa using hm))).1, etcd_dist.initGlobal_init,
    fun m hm => (etcd_dist.start_state (machine_state d hn (by simpa using hm))).2⟩

theorem k8s_robust_nocrash.premisesSat :
    assumption_sat% k8s_robust_nocrash.spec without [Henv, Hfips, Hmux] := by
  intros
  exact ⟨witnessDeployment, _, etcd_dist.witnessDeployment_boot,
    etcd_dist.serverStates witnessDeployment.cluster, etcd_dist.clientStates orchCount,
    etcd_dist.clientStates witnessDeployment.nodeCount, etcd_dist.initGlobal,
    etcd_dist.serverStates_start _ etcd_dist.witnessDeployment_names, etcd_dist.clientStates_start _,
    etcd_dist.clientStates_start _, etcd_dist.serverStates_env _ _, etcd_dist.witnessStates_env _ _ _ _,
    robustStart_nocrash _ etcd_dist.witnessDeployment_names⟩

end k8s_dist
end EtcdGrove
end Perennial

end

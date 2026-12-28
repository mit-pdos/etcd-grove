/- Lean-first (no Rocq counterpart).

# `etcd/dist`: the distributed theorems' premises are satisfiable

`assumption_sat%` (`Robustness/AssumptionSat.lean`): the premises of `etcd_robust.spec` and
`etcd_robust_nocrash.spec` (`Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/TopLevelRobustness.lean`)
hold together with `Robust`'s antecedents, at the deployment `witnessDeployment` (the witness member
`putgetd` alone, one KV workload with two client machines and a read proxy), from the per-premise lemmas of
`PremiseWitness.lean`: bootstrap's results as Go computes them (`witnessDeployment_boot`, from
`bootFacts_witness`: the member id SHA-1's, evaluated by the kernel), the start states `Hσs`, `Hσc`, `Hσn`
(`serverStates_start`, `clientStates_start`), every machine a fresh process in its extensions' initial
state (`witnessPlan_robustStart`, using `robustStart_crash`).

`etcd_robust.premisesSat_discovery`: the same premises at a deployment with a discovery service, `witnessDiscDeployment`
(`DiscoveryWitness.lean`; it passes the deployment's check, `witnessDiscDeployment_wf`): the service's member and the machine that writes the
cluster's size are among the machines.

**Left out** (`etc/premise-witness-baseline.txt`, class `opaque`):
- `Henv` (`EtcdEnv`): at `witnessDeployment` it is exactly the opaque environment propositions
  (`etcdEnv_iff`), which no Lean proof can establish.
- `HEnv` (`EtcdVerifyOff`) and `Hfips` (`GodebugFips140Off`): over the opaque run values `etcdVerifyEnv`,
  `godebugFips140`; each holds when its variable is unset (`etcdVerifyOff_unset`,
  `godebugFips140Off_unset`);
- `Hmux` (#85 S4): over the opaque run value `net.http.godebugHttpmuxgo121`, as etcd/all's.

Checked by `etc/premise-witness.py`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelRobustness
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.PremiseWitness
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DiscoveryWitness

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Robustness

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall etcdNetExts_hasClock

/- Use a real split of the two KV machines. The equality also checks that
   this witness takes the proxy branch and preserves the direct second slot. -/
section
variable [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]

def witnessPlan : readlaunch.Plan := ⟨go!"10.78.0.3:2379", 1, witnessClientσ⟩

theorem witnessPlan_enabled : witnessPlan.enabled witnessDeployment := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ⟨⟨W64 0, W64 2, W64 20⟩, by simp [witnessDeployment], rfl, ?_⟩⟩ <;>
    simp only [witnessPlan] <;> decide +kernel

theorem witnessPlan_starts : readlaunch.starts (some witnessPlan) := by
  intro r hr
  obtain rfl := Option.mem_some_iff.mp hr
  exact ⟨clientStart_witness, rfl⟩

theorem witnessPlan_programs : readlaunch.programs witnessDeployment (clientStates 1) (clientStates 2) (some witnessPlan) =
    [(clientProg witnessDeployment 0, witnessClientσ),
     (readlaunch.nodeProg witnessDeployment 0 witnessPlan.addr, witnessClientσ),
     (nodeProg witnessDeployment 1, witnessClientσ),
     (readlaunch.serveProg witnessDeployment witnessPlan.addr, witnessClientσ)] := by
  rw [readlaunch.programs, ite_eq_left witnessPlan_enabled]
  rfl

theorem witnessPlan_robustStart :
    RobustStart (servers witnessDeployment (serverStates witnessDeployment))
      (readlaunch.programs witnessDeployment (clientStates 1) (clientStates 2) (some witnessPlan))
      initGlobal := by
  rw [witnessPlan_programs]
  have hs := robustStart_crash witnessDeployment witnessDeployment_names
  refine ⟨fun m hm => ?_, hs.2.1, fun m hm => ?_⟩
  · rcases List.mem_append.mp hm with h | h
    · exact hs.1 _ (List.mem_append_left _ h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact (start_state (Or.inr rfl)).1
  · rcases List.mem_append.mp hm with h | h
    · exact hs.2.2 _ (List.mem_append_left _ h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact (start_state (Or.inr rfl)).2

/-- The witness has no discovery service: no machine is added. -/
theorem witness_discoverySize : discoverySize witnessDeployment witnessClientσ = [] := by
  unfold discoverySize; rw [ite_eq_left (show witnessDeployment.discovery = [] from rfl)]

theorem witnessPlan_robustStart_disc :
    RobustStart (servers witnessDeployment (serverStates witnessDeployment) ++ discoveryServers witnessDeployment [])
      (readlaunch.programs witnessDeployment (clientStates 1) (clientStates 2) (some witnessPlan) ++
        discoverySize witnessDeployment witnessClientσ) initGlobal := by
  rw [witness_discoverySize, show discoveryServers witnessDeployment [] = [] from rfl, List.append_nil, List.append_nil]
  exact witnessPlan_robustStart

theorem witnessPlan_robustStart_nocrash :
    RobustStart [] (servers witnessDeployment (serverStates witnessDeployment) ++ discoveryServers witnessDeployment [] ++
      readlaunch.programs witnessDeployment (clientStates 1) (clientStates 2) (some witnessPlan) ++
        discoverySize witnessDeployment witnessClientσ) initGlobal := by
  have h := witnessPlan_robustStart_disc
  rw [List.append_assoc]
  exact ⟨fun m hm => h.1 m (by simpa using hm), h.2.1, fun m hm => h.2.2 m (by simpa using hm)⟩

theorem witnessStates_env_disc (d : Deployment) (n₁ n₂ : Nat) (k : GoString) :
    ∀ σ ∈ serverStates d ++ clientStates n₁ ++ clientStates n₂ ++ [] ++ [witnessClientσ],
      (extLocal Fs.fsExt σ.world).env k = go!"" := by
  intro σ hσ
  rw [List.append_nil] at hσ
  rcases List.mem_append.mp hσ with h | h
  · exact witnessStates_env d n₁ n₂ k σ h
  · exact clientStates_env 1 k σ (by rw [List.mem_singleton.mp h]; simp [clientStates])

/-! ### With a discovery service -/

open discWitness in
theorem witnessDisc_names : ∀ m ∈ witnessDiscDeployment.members ++ witnessDiscDeployment.discovery, typed.nameOk m.name = true := by
  intro m hm
  rcases List.mem_append.mp hm with h | h
  · exact witnessDeployment_names m h
  · obtain rfl := List.mem_singleton.mp h; decide

open discWitness in
/-- The service's member's machine, and the machine that writes the size, are among the crashing and the stable ones. -/
theorem witnessDisc_machines :
    discoveryServers witnessDiscDeployment (serverStates witnessDiscDeployment.discoveryService) =
        [(discoveryProg witnessDiscDeployment 0, memberState discWitness.name)] ∧
      discoverySize witnessDiscDeployment witnessClientσ = [(discoverySizeProg witnessDiscDeployment, witnessClientσ)] :=
  ⟨rfl, by unfold discoverySize; rw [ite_eq_right (show witnessDiscDeployment.discovery ≠ [] from List.cons_ne_nil _ _)]⟩

open discWitness in
theorem witnessDisc_robustStart :
    RobustStart (servers witnessDiscDeployment (serverStates witnessDiscDeployment) ++
        discoveryServers witnessDiscDeployment (serverStates witnessDiscDeployment.discoveryService))
      (readlaunch.programs witnessDiscDeployment (clientStates 1) (clientStates 2) none ++
        discoverySize witnessDiscDeployment witnessClientσ) initGlobal := by
  rw [witnessDisc_machines.1, witnessDisc_machines.2]
  have hs := robustStart_crash witnessDiscDeployment (fun m h => witnessDisc_names m (List.mem_append_left _ h))
  have hd := start_state (σ := memberState discWitness.name) (Or.inl ⟨discWitness.name, by decide, rfl⟩)
  have hz := start_state (σ := witnessClientσ) (Or.inr rfl)
  refine ⟨fun m hm => ?_, hs.2.1, fun m hm => ?_⟩
  · rcases List.mem_append.mp hm with h | h <;> rcases List.mem_append.mp h with h | h
    · exact hs.1 _ (List.mem_append_left _ h)
    · rw [List.mem_singleton.mp h]; exact hd.1
    · exact hs.1 _ (List.mem_append_right _ h)
    · rw [List.mem_singleton.mp h]; exact hz.1
  · rcases List.mem_append.mp hm with h | h <;> rcases List.mem_append.mp h with h | h
    · exact hs.2.2 _ (List.mem_append_left _ h)
    · rw [List.mem_singleton.mp h]; exact hd.2
    · exact hs.2.2 _ (List.mem_append_right _ h)
    · rw [List.mem_singleton.mp h]; exact hz.2

open discWitness in
theorem witnessDisc_env (k : GoString) :
    ∀ σ ∈ serverStates witnessDiscDeployment ++ clientStates 1 ++ clientStates 2 ++ serverStates witnessDiscDeployment.discoveryService ++
      [witnessClientσ], (extLocal Fs.fsExt σ.world).env k = go!"" := by
  intro σ hσ
  rcases List.mem_append.mp hσ with h | h
  · rcases List.mem_append.mp h with h | h
    · exact witnessStates_env _ _ _ k σ h
    · exact serverStates_env _ k σ h
  · exact clientStates_env 1 k σ (by rw [List.mem_singleton.mp h]; simp [clientStates])

end

theorem etcd_robust_nocrash.premisesSat :
    assumption_sat% etcd_robust_nocrash.spec without [Henv, Hfips, Hmux] := by
  intros
  exact ⟨witnessDeployment, _, witnessDeployment_boot, [], fun h => absurd rfl h, serverStates witnessDeployment,
    clientStates witnessDeployment.workloads.length, clientStates witnessDeployment.nodeList.length,
    initGlobal, [], witnessClientσ, ⟨rfl, fun p h => absurd h (by simp)⟩, clientStart_witness,
    some witnessPlan, witnessPlan_starts, serverStates_start _ witnessDeployment_names,
    clientStates_start _, clientStates_start _,
    fun σ h => serverStates_env witnessDeployment _ σ (by simpa using h), witnessStates_env_disc _ _ _ _,
    witnessPlan_robustStart_nocrash⟩

theorem etcd_robust.premisesSat :
    assumption_sat% etcd_robust.spec without [Henv, Hfips, Hmux] := by
  intros
  exact ⟨witnessDeployment, _, witnessDeployment_boot, [], fun h => absurd rfl h, serverStates witnessDeployment,
    clientStates witnessDeployment.workloads.length, clientStates witnessDeployment.nodeList.length,
    initGlobal, [], witnessClientσ, ⟨rfl, fun p h => absurd h (by simp)⟩, clientStart_witness,
    some witnessPlan, witnessPlan_starts, serverStates_start _ witnessDeployment_names,
    clientStates_start _, clientStates_start _,
    fun σ h => serverStates_env witnessDeployment _ σ (by simpa using h), witnessStates_env_disc _ _ _ _,
    witnessPlan_robustStart_disc⟩

open discWitness in
/-- **The premises hold together at a deployment with a discovery service** (`witnessDiscDeployment`), too. -/
theorem etcd_robust.premisesSat_discovery :
    assumption_sat% etcd_robust.spec without [Henv, Hfips, Hmux] := by
  intros
  exact ⟨witnessDiscDeployment, _, bootFacts_witness witnessDiscDeployment rfl rfl, discBoot, fun _ => discBootFacts,
    serverStates witnessDiscDeployment, clientStates 1, clientStates 2, initGlobal,
    serverStates witnessDiscDeployment.discoveryService, witnessClientσ,
    serverStates_start witnessDiscDeployment.discoveryService (fun m h => witnessDisc_names m (List.mem_append_right _ h)),
    clientStart_witness, none, fun r hr => absurd hr (by simp),
    serverStates_start _ (fun m h => witnessDisc_names m (List.mem_append_left _ h)), clientStates_start _, clientStates_start _,
    fun σ h => by
      rcases List.mem_append.mp h with h | h
      · exact serverStates_env _ _ σ h
      · exact serverStates_env _ _ σ h,
    witnessDisc_env _, witnessDisc_robustStart⟩

end etcd_dist
end EtcdGrove
end Perennial

end

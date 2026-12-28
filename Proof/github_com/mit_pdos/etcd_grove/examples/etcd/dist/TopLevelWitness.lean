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
  refine ⟨rfl, ?_, ?_, ?_, ?_, ⟨⟨W64 0, W64 2, W64 20⟩, by simp [witnessDeployment], rfl, ?_⟩⟩ <;>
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

end

/-- PutGet has one orchestrator and no separate node. -/
def backupDeployment : Deployment :=
  { satD with workloads := [⟨W64 4, W64 0, W64 0⟩], nodes := [[]] }

open etcd_putget_dist in
theorem backupDeployment_eligible : backupEligible backupDeployment := by
  let t : typed.Deployment := ⟨satD.members, satD.token, ⟨.off, 1, 1, false, 0⟩, [.putget], [[]]⟩
  refine ⟨rfl, rfl, rfl, t, ⟨rfl, rfl, ?_, .cons rfl .nil, rfl⟩, ?_⟩
  · unfold typed.ServerCfg.Encodes backupDeployment satD t
    decide
  have hi : t.ids = [etcd_putget_dist.pgId] := satD_ids
  have ha : t.addrs = [peerA, clientA] := rfl
  unfold typed.Deployment.WellFormed leaseIdsApart typed.maxMembers typed.maxLen typed.maxNameLen
  rw [hi, ha]
  refine ⟨by simp [t, satD], by simp [t, satD], ?_, ?_, ?_, rfl, ?_, by simp, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [t, satD], ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    simp only [t, satD, List.mem_singleton] at hm
    subst hm
    decide +kernel
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel
  · decide +kernel
  · simp [t, typed.Workload.nodeCount]
  · simp only [List.mem_singleton, forall_eq]
    unfold pgId; decide +kernel
  · simp only [List.mem_singleton, forall_eq]
    unfold pgId; decide +kernel
  · simp [t, typed.Workload.grantsLeases]
  · show satD.token ≠ []
    decide +kernel
  · show typed.ServerCfg.Supported ⟨.off, 1, 1, false, 0⟩
    decide
  · show typed.Compatible [.putget]
    decide
  · simp [t, typed.Workload.BoundsOk]
  · simp [t, typed.Workload.needsAuth]
  · simp [t]
  · simp [t]
  · intro m hm
    simp only [t, satD, List.mem_singleton] at hm
    subst hm
    decide +kernel
  · intro a h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel
  · show satD.token.length ≤ 255
    decide +kernel
  · simp [t, typed.Workload.needsHealth]
  · simp [t]

/-- Witness the enabled launch, including both disks and the live server.
The environment and Go table bindings remain separate. -/
theorem backupDeployment_start [GoGlobalContext] [lctx : GoLocalContext] [GoSemanticsFunctions] :
    BootFacts backupDeployment etcd_putget_dist.pgBoot ∧
    stablePrograms backupDeployment [witnessClientσ] [] none true =
      [(backupWriter backupDeployment, witnessClientσ), backupMachine witnessMember] ∧
    RobustStart (servers backupDeployment [witnessMemberσ])
      (stablePrograms backupDeployment [witnessClientσ] [] none true) initGlobal := by
  rw [stablePrograms, ite_eq_left ⟨rfl, backupDeployment_eligible⟩]
  refine ⟨bootFacts_witness _ rfl rfl, rfl, ?_⟩
  have hm : Fresh lctx witnessMemberσ ∧ extsInitLocal witnessMemberσ initGlobal :=
    start_state (Or.inl ⟨witnessMember.name, by decide, rfl⟩)
  have hc : Fresh lctx witnessClientσ ∧ extsInitLocal witnessClientσ initGlobal :=
    start_state (Or.inr rfl)
  have hb : Fresh lctx snapshotClientState ∧ extsInitLocal snapshotClientState initGlobal :=
    ⟨fresh_freshState _, trivial, snapshotClientState_start.1, rfl, trivial, rfl, trivial, trivial⟩
  change RobustStart [(serverProg backupDeployment 0, witnessMemberσ)]
    [(backupWriter backupDeployment, witnessClientσ), backupMachine witnessMember] initGlobal
  refine ⟨?_, initGlobal_init, ?_⟩
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl
    · exact hm.1
    · exact hc.1
    · exact hb.1
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl
    · exact hm.2
    · exact hc.2
    · exact hb.2

theorem etcd_robust_nocrash.premisesSat :
    assumption_sat% etcd_robust_nocrash.spec without [Henv, Hfips, Hmux] := by
  intros
  exact ⟨witnessDeployment, _, witnessDeployment_boot, serverStates witnessDeployment,
    clientStates witnessDeployment.workloads.length, clientStates witnessDeployment.nodeList.length,
    initGlobal, some witnessPlan, witnessPlan_starts, false, (by simp), serverStates_start _ witnessDeployment_names,
    clientStates_start _, clientStates_start _,
    serverStates_env _ _, witnessStates_env _ _ _ _,
    by simp only [stablePrograms, Bool.false_eq_true, false_and, ↓reduceIte]; exact witnessPlan_robustStart⟩

theorem etcd_robust.premisesSat :
    assumption_sat% etcd_robust.spec without [Henv, Hfips, Hmux] := by
  intros
  exact ⟨witnessDeployment, _, witnessDeployment_boot, serverStates witnessDeployment,
    clientStates witnessDeployment.workloads.length, clientStates witnessDeployment.nodeList.length,
    initGlobal, some witnessPlan, witnessPlan_starts, false, (by simp), serverStates_start _ witnessDeployment_names,
    clientStates_start _, clientStates_start _,
    serverStates_env _ _, witnessStates_env _ _ _ _,
    by simp only [stablePrograms, Bool.false_eq_true, false_and, ↓reduceIte]; exact witnessPlan_robustStart⟩

end etcd_dist
end EtcdGrove
end Perennial

end

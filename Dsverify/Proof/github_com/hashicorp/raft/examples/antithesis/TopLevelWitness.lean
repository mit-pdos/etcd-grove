/- Lean-first (no Rocq counterpart).

# Its top-level statement's premises are satisfiable

`premise_sat%` (`Robustness/PremiseSat.lean`): the statement of
`Dsverify/Spec/github_com/hashicorp/raft/examples/antithesis/TopLevelRobustness.lean`
(`hraft_antithesis_robust_nocrash`, #68 H2) has premises that hold together with `Robust`'s
antecedents, at the kit's old deployment with a collector (`witnessDeployment`): fresh machines with
no listener and no connection (the statement has no other premise). Checked by
`etc/premise-witness.py`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.TopLevelRobustness
public import Robustness.PremiseSat

@[expose] public section

noncomputable section

set_option maxRecDepth 100000

namespace Perennial
namespace github_com.hashicorp.raft.examples.antithesis

open Iris Iris.BI Net
section nocrash
attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet

open Robustness

/-- The kit's old deployment (six servers, five clients), the collector on machine 12, pre-vote on. -/
def witnessDeployment : hraft_ant.Deployment :=
  { kit := hraft_dist.kitDeployment, collector := go!"10.77.12.1:7700", preVote := true }

theorem hraft_antithesis_robust_nocrash.premisesSat :
    premise_sat% hraft_antithesis_robust_nocrash.spec := by
  intros
  have hs : ∀ m, m ∈ [] ++ hraft_ant.machines witnessDeployment
      (fun _ => freshState ((default : Net.NetLocal), ((), ()))) →
      m.2 = freshState ((default : Net.NetLocal), ((), ())) := by
    simp [hraft_ant.machines]
    rintro a b (⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩) <;> rfl
  exact ⟨witnessDeployment, fun _ => freshState ((default : Net.NetLocal), ((), ())),
    (⟨((default : Net.NetGlobal), ((), ())), ∅⟩ : GlobalState),
    robustStart_same hs (fresh_freshState _) (by exts_init) (by exts_init)⟩

end nocrash

end github_com.hashicorp.raft.examples.antithesis
end Perennial

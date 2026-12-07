/- Lean-first (no Rocq counterpart).

# Its top-level statement's premises are satisfiable

`assumption_sat%` (`Robustness/AssumptionSat.lean`): the statement of `Net/Spec/github_com/mit_pdos/etcd_grove/examples/lib/remote/counter/TopLevelRobustness.lean` has premises that hold
together with `Robust`'s antecedents: four fresh machines with no listener, no connection, and `DistDeploy`'s addresses (`counterAddrs`, distinct and valid, by evaluation). Checked by `etc/premise-witness.py`.
-/
module

public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.counter.TopLevelRobustness
public import Robustness.AssumptionSat

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.lib.remote.counter



open Iris Iris.BI Net
attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasClock

open Robustness

theorem counter_remote_robust.premisesSat : assumption_sat% counter_remote_robust.spec := by
  intros
  have hs : ∀ m, m ∈ [] ++ system (freshState ((default : Net.NetLocal), ((), default, ()))) (freshState ((default : Net.NetLocal), ((), default, ()))) (freshState ((default : Net.NetLocal), ((), default, ()))) (freshState ((default : Net.NetLocal), ((), default, ()))) → m.2 = freshState ((default : Net.NetLocal), ((), default, ())) := by simp [system]
  refine ⟨freshState ((default : Net.NetLocal), ((), default, ())), freshState ((default : Net.NetLocal), ((), default, ())), freshState ((default : Net.NetLocal), ((), default, ())), freshState ((default : Net.NetLocal), ((), default, ())), (⟨((default : Net.NetGlobal), ((), default, ())), ∅⟩ : GlobalState), 0,
    ⟨by unfold counterAddrs; decide, by unfold counterAddrs; decide, rfl, fun m hm => by rw [hs m (by simpa using hm)]; rfl⟩,
    robustStart_same hs (fresh_freshState _) (by exts_init) (by exts_init)⟩

end github_com.mit_pdos.etcd_grove.examples.lib.remote.counter
end Perennial

end

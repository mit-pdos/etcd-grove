/- Lean-first (no Rocq counterpart).

# Its top-level statement's premises are satisfiable

`premise_sat%` (`Robustness/PremiseSat.lean`): the statement of
`Vr/Spec/github_com/tangledbytes/go_vsr/examples/vsrnet/TopLevelRobustness.lean` has no premise beyond
`Robust`'s antecedents, which hold together: here at the empty deployment (one fresh machine, the
orchestrator's, no listener, no connection). Checked by `etc/premise-witness.py`.
-/
module

public import Vr.Spec.github_com.tangledbytes.go_vsr.examples.vsrnet.TopLevelRobustness
public import Robustness.PremiseSat

@[expose] public section

noncomputable section

set_option maxRecDepth 100000

namespace Perennial
namespace github_com.tangledbytes.go_vsr.examples.vsrnet

open Iris Iris.BI Net
attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet

open Robustness

theorem vr_robust.premisesSat : premise_sat% vr_robust.spec := by
  intros
  have hs : ∀ m, m ∈ [] ++ vr_dist.machines ⟨[], []⟩ (fun _ => freshState ((default : Net.NetLocal), ((), ()))) →
      m.2 = freshState ((default : Net.NetLocal), ((), ())) := by simp [vr_dist.machines]
  exact ⟨⟨[], []⟩, fun _ => freshState ((default : Net.NetLocal), ((), ())),
    (⟨((default : Net.NetGlobal), ((), ())), ∅⟩ : GlobalState), 0,
    robustStart_same hs (fresh_freshState _) (by exts_init) (by exts_init)⟩

end github_com.tangledbytes.go_vsr.examples.vsrnet
end Perennial

end

/- Lean-first (no Rocq counterpart).

# Its top-level statement's premises are satisfiable

`assumption_sat%` (`Robustness/AssumptionSat.lean`): the statement of `Net/Spec/github_com/mit_pdos/etcd_grove/examples/net/preface/TopLevelRobustness.lean` has premises that hold
together with `Robust`'s antecedents: every machine fresh with no listener, and no connection (`Robust`'s `extsInitGlobal`). Checked by `etc/premise-witness.py`.
-/
module

public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.net.preface.TopLevelRobustness
public import Robustness.AssumptionSat

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.net.preface



open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
attribute [local instance] netExts netExtsSemantics netExtsInterp netExts_hasNet netExts_hasClock

open Robustness

theorem preface_crash_robust.premisesSat : assumption_sat% preface_crash_robust.spec := by
  intros
  refine ⟨freshState ((default : Net.NetLocal), ((), default, ())), freshState ((default : Net.NetLocal), ((), default, ())), freshState ((default : Net.NetLocal), ((), default, ())), (⟨((default : Net.NetGlobal), ((), default, ())), ∅⟩ : GlobalState), 0, robustStart_same (σ := freshState ((default : Net.NetLocal), ((), default, ()))) (by simp [system]) (fresh_freshState _)
    (by exts_init) (by exts_init)⟩

end github_com.mit_pdos.etcd_grove.examples.net.preface
end Perennial

end

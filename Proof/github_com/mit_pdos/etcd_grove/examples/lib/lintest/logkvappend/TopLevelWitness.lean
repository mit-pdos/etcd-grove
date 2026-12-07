/- Lean-first (no Rocq counterpart).

# `lib/lintest/logkvappend`: its top-level statements' premises are satisfiable

`assumption_sat%` (`Robustness/AssumptionSat.lean`): each statement of `Spec/github_com/mit_pdos/etcd_grove/examples/lib/lintest/logkvappend/TopLevelRobustness.lean` has premises that hold
together with `Robust`'s antecedents (one fresh machine, whose only extension is Go's reflection, `Robustness.goExts`).
Checked by `etc/premise-witness.py`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.logkvappend.TopLevelRobustness
public import Robustness.AssumptionSat

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lintest
namespace logkvappend

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
attribute [local instance] Robustness.goExts Robustness.goExtsSemantics Robustness.goExtsInterp Robustness.goExts_hasClock

open Robustness

theorem logkvappend_robust.premisesSat : assumption_sat% logkvappend_robust.spec := by
  intros
  exact ⟨freshState ((), default, PUnit.unit), ⟨((), default, PUnit.unit), ∅⟩,
    (robustStart_one (fresh_freshState _) (by exts_init) (by exts_init)).1⟩

end logkvappend
end lintest
end EtcdGrove
end Perennial

end

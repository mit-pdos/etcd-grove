/- Lean-first (no Rocq counterpart).

# `raft/kvwitness`: its top-level statements' premises are satisfiable

`assumption_sat%` (`Robustness/AssumptionSat.lean`): each statement of `RaftWitness/Spec/github_com/mit_pdos/etcd_grove/examples/raft/kvwitness/TopLevelRobustness.lean` has premises that hold
together with `Robust`'s antecedents (one fresh machine, its extension `idIssueExt` in any state).
Checked by `etc/premise-witness.py`.

The `fips140` premise (an opaque fact about the run's environment, `crypto.fips140.godebugFips140`)
is the witnesses' hypothesis `hfips`: the premises hold together when the setting is unset or `off`.
-/
module

public import RaftWitness.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvwitness.TopLevelRobustness
public import Robustness.AssumptionSat

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
attribute [local instance] trivialExts trivialExtsSemantics trivialExtsInterp trivialExts_hasClock

open Robustness

theorem kv_porcupine_robust.premisesSat
    (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") :
    assumption_sat% kv_porcupine_robust.spec := by
  intros
  exact ⟨freshState ((∅ : IdIssueState), ((), default, ())), ⟨((), ((), default, ())), ∅⟩,
    hfips, (robustStart_one (fresh_freshState _) (by exts_init) (by exts_init)).1⟩

theorem raft_kvwitness_porcupine_robust.premisesSat
    (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") :
    assumption_sat% raft_kvwitness_porcupine_robust.spec := by
  intros
  exact ⟨freshState ((∅ : IdIssueState), ((), default, ())), ⟨((), ((), default, ())), ∅⟩,
    hfips, (robustStart_one (fresh_freshState _) (by exts_init) (by exts_init)).1⟩

end EtcdGrove
end Perennial

end

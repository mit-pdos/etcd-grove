/- Lean-first (no Rocq counterpart).

# `raft/antithesis`: its top-level statement's premises are satisfiable

`assumption_sat%` (`Robustness/AssumptionSat.lean`): `raft_antithesis_robust_durable`
(`Spec/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/TopLevelRobustness.lean`) has no
premise beyond its instance binders (the package assumptions) and the `fips140` setting, so it holds with
`Robust`'s antecedents: one fresh machine, its extension `idIssueExt` in its initial state. Checked
by `etc/premise-witness.py`.

The `fips140` premise (an opaque fact about the run's environment, `crypto.fips140.godebugFips140`)
is the witnesses' hypothesis `hfips`: the premises hold together when the setting is unset or `off`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.TopLevelRobustness
public import Robustness.AssumptionSat

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode
attribute [local instance] trivialExts trivialExtsSemantics trivialExtsInterp trivialExts_hasExt trivialExts_hasClock

open Robustness

theorem raft_antithesis_robust_durable.premisesSat
    (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") :
    assumption_sat% raft_antithesis_robust_durable.spec := by
  intros
  exact ⟨freshState ((∅ : IdIssueState), ((), default, ())), ⟨((), ((), default, ())), ∅⟩,
    hfips, (robustStart_one (fresh_freshState _) (by exts_init) (by exts_init)).1⟩

end EtcdGrove
end Perennial

end

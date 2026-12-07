/- Lean-first (no Rocq counterpart).

# `raft/tracecheck`: its top-level statement's premises are satisfiable

`assumption_sat%` (`Robustness/AssumptionSat.lean`): `raft_tracecheck_robust`
(`RaftTla/Spec/github_com/mit_pdos/etcd_grove/examples/raft/tracecheck/TopLevelRobustness.lean`) has
premises that hold together with `Robust`'s antecedents (one fresh machine, its extension `idIssueExt`
in any state). It has no premise of its own (2026-11-28: the Iris premise `Hprem`, `proto.Marshal`'s
contract at the bootstrap log's conf changes, is now `proto.wp_MarshalBootConfChange`, until 2026-12-03
the trust-boundary axiom `proto.MarshalBootConfChange.wp_proof` and since a theorem over the protobuf
model, #37 S3d; the bootstrap log's pure facts, a premise until 2026-11-24, are
proved, `tracecheck.bootLogFacts_bootLog`). Checked by `etc/premise-witness.py`.

The `fips140` premise (an opaque fact about the run's environment, `crypto.fips140.godebugFips140`)
is the witnesses' hypothesis `hfips`: the premises hold together when the setting is unset or `off`.
-/
module

public import RaftTla.Spec.github_com.mit_pdos.etcd_grove.examples.raft.tracecheck.TopLevelRobustness
public import Robustness.AssumptionSat

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
attribute [local instance] trivialExts trivialExtsSemantics trivialExtsInterp trivialExts_hasExt trivialExts_hasClock

open Robustness

theorem raft_tracecheck_robust.premisesSat
    (hfips : crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") :
    assumption_sat% raft_tracecheck_robust.spec := by
  intros
  exact ⟨freshState ((∅ : IdIssueState), ((), default, ())), ⟨((), ((), default, ())), ∅⟩,
    hfips, (robustStart_one (fresh_freshState _) (by exts_init) (by exts_init)).1⟩

end EtcdGrove
end Perennial

end

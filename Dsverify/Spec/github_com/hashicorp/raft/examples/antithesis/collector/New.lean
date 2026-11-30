/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `collector.New`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.collector.Defs
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.NewChecker

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.collector.Assumptions]

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace github_com.hashicorp.raft.examples.antithesis.collector EtcdGrove.HraftCollect

/-- `New(n, cfg, dump)` (`n < 2^63`: `make`'s length; `cfg` within the checker's bound): a new collector,
its fixed fields (`collectorRO`: its dump `dump`), its mutex unlocked and not yet shared, and its state
`CollState.init n cfg` (`n` nodes with no report, the checker of `cfg` at its start). -/
abbrev github_com.hashicorp.raft.examples.antithesis.collector.New.spec : Prop :=
  ∀ (n : w64) (cp : Loc) (cfg : EtcdGrove.HraftCheck.Config) (dump : github_com.hashicorp.raft.examples.antithesis.collector.Dump),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.collector ∗ configRO cp cfg ∗ ⌜Config.Bounded cfg ∧ uint.nat n < 2 ^ 63⌝ }}
    (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.collector.New)) (Val #n)) (Val #cp)) (Val #dump))
  {{ (p : Loc), RET #p; ∃ cl : CollPtrs, collectorRO p cl ∗ ⌜cl.dump = dump⌝ ∗
      cl.mu ↦ (zero_val sync.Mutex) ∗ collectorOwn p cl (CollState.init (uint.nat n) cfg) }}

end spec

end Perennial

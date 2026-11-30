/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `collector.New`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.collector.Defs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.collector.Proto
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

/-- `New(n, cfg, nil)` (`n < 2^63`: `make`'s length; `cfg` within the checker's bound), given the report
protocol `P`'s ghost at the start (`n` nodes with no report, the checker of `cfg` at its start): a
collector of `P`, not nil (`isCollector`: its lock holds `CollState.init n cfg`, within budget one). -/
abbrev github_com.hashicorp.raft.examples.antithesis.collector.New.spec : Prop :=
  ∀ (P : ReportProto GF) (n : w64) (cp : Loc) (cfg : EtcdGrove.HraftCheck.Config) (dump : github_com.hashicorp.raft.examples.antithesis.collector.Dump),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.collector ∗ configRO cp cfg ∗ P.G (List.replicate (uint.nat n) (W64 0, W64 0)) { state := init0 cfg } ∗
      ⌜Config.Bounded cfg ∧ uint.nat n < 2 ^ 63 ∧ dump = interface.nil⌝ }}
    (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.collector.New)) (Val #n)) (Val #cp)) (Val #dump))
  {{ (p : Loc), RET #p; isCollector P p ∗ ⌜p ≠ null⌝ }}

end spec

end Perennial

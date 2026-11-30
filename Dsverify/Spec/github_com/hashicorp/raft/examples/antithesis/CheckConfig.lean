/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `antithesis.CheckConfig`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Defs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.Assumptions]

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace github_com.hashicorp.raft.examples.antithesis hraft_ant

/-- `CheckConfig(d)` of a well-formed deployment `D`: the checker's configuration `hraft_ant.checkCfg D`
(the servers' names, `Nil` `""`, the run's pre-vote, snapshots on), within the checker's bound. -/
abbrev github_com.hashicorp.raft.examples.antithesis.CheckConfig.spec : Prop :=
  ∀ (v : github_com.hashicorp.raft.examples.antithesis.Deployment) (D : hraft_ant.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis ∗ hraft_ant.deployRepr v D ∗ ⌜hraft_ant.wellFormed D⌝ }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.CheckConfig)) (Val #v))
  {{ (p : Loc), RET #p; configRO p (hraft_ant.checkCfg D) ∗ ⌜Config.Bounded (hraft_ant.checkCfg D)⌝ }}

end spec

end Perennial

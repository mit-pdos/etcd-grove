/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `antithesis.raftConfig`'s spec.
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

/-- `raftConfig(id, tm, preVote)` with timers raft accepts (`timingOk`): a new configuration of server
`sidOf id` (`raftCfgOk`: what the kit's `cfgOk` asks but pre-vote, `PreVoteDisabled = !preVote`;
`RestoreCommittedLogs` off; the timers `tm`'s; a snapshot threshold no log reaches). -/
abbrev github_com.hashicorp.raft.examples.antithesis.raftConfig.spec : Prop :=
  ∀ (id : w64) (tm : github_com.hashicorp.raft.examples.antithesis.Timing) (preVote : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis ∗ ⌜hraft_ant.timingOk tm⌝ }}
    (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.raftConfig)) (Val #id)) (Val #tm)) (Val #preVote))
  {{ (p : Loc), RET #p; ∃ c : github_com.hashicorp.raft.Config, p ↦ c ∗
      ⌜hraft_ant.raftCfgOk c (github_com.hashicorp.raft.examples.hraftnet.sidOf id) tm preVote⌝ }}

end spec

end Perennial

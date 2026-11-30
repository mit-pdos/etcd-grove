/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `antithesis.ReportRetry`'s spec.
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

/-- `ReportRetry()`: `ReportRetryMs` (5 ms) as a duration. -/
abbrev github_com.hashicorp.raft.examples.antithesis.ReportRetry.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.ReportRetry)) (Val #()))
  {{ RET #(W64 5000000); True }}

end spec

end Perennial

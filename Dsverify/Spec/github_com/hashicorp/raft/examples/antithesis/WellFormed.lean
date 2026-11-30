/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `antithesis.WellFormed`'s spec.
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

/-- `WellFormed(d)`: whether the deployment `D` the Go value holds is one the programs run
(`hraft_ant.wellFormed`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.WellFormed.spec : Prop :=
  ∀ (v : github_com.hashicorp.raft.examples.antithesis.Deployment) (D : hraft_ant.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis ∗ hraft_ant.deployRepr v D }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.WellFormed)) (Val #v))
  {{ RET #(decide (hraft_ant.wellFormed D)); True }}

end spec

end Perennial

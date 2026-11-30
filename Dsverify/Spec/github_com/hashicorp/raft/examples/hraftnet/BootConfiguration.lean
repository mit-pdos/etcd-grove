/- Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `hraftnet.BootConfiguration`'s spec (`export.go`: the exported
wrapper of `bootConfiguration`, for the traced deployment `examples/antithesis`): `bootConfiguration`'s. -/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.ServerDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]

open github_com.hashicorp.raft github_com.hashicorp.raft.examples.hraftnet

/-- `BootConfiguration(n0)`, `n0 < 2 ^ 63`: the configuration of servers `1..n0`, voters
(`bootSrvs`), its servers' slice owned. -/
abbrev github_com.hashicorp.raft.examples.hraftnet.BootConfiguration.spec : Prop :=
  ∀ (n0 : Nat), n0 < 2 ^ 63 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet }}
      (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.BootConfiguration)) (Val #(W64 (n0 : Int))))
    {{ (c : Configuration), RET #c; c.Servers' ↦* bootSrvs n0 }}

end spec

end Perennial

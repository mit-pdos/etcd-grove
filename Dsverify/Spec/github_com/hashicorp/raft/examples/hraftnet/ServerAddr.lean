/- Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `hraftnet.ServerAddr`'s spec (`export.go`: the exported
wrapper of `serverAddr`, for the traced deployment `examples/antithesis`): `serverAddr`'s. -/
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

/-- `ServerAddr(s)`: server `s`'s raft address, its ID (`sidOf`). -/
abbrev github_com.hashicorp.raft.examples.hraftnet.ServerAddr.spec : Prop :=
  ∀ (s : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet }}
      (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.ServerAddr)) (Val #s))
    {{ RET #(sidOf s); True }}

end spec

end Perennial

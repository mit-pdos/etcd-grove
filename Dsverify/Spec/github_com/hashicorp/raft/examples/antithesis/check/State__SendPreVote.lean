/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): M 124-128 `SendPreVote(i)`: `State.sendPreVote`'s successor, owned, or `ok = false` (`NodeActionSpec`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.SpecVocab

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

/-- M 124-128 `SendPreVote(i)`: `State.sendPreVote`'s successor, owned, or `ok = false` (`NodeActionSpec`). -/
abbrev State.SendPreVote.spec : Prop :=
  NodeActionSpec (GF := GF) go!"SendPreVote" State.sendPreVote

end spec

end HraftCheck
end EtcdGrove
end Perennial

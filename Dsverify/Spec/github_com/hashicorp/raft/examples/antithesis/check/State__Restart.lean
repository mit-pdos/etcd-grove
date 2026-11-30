/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): M 421-426 `Restart(i)`: `State.restart`'s successor, owned (`NodeStepSpec`).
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

/-- M 421-426 `Restart(i)`: `State.restart`'s successor, owned (`NodeStepSpec`). -/
abbrev State.Restart.spec : Prop :=
  NodeStepSpec (GF := GF) go!"Restart" State.restart

end spec

end HraftCheck
end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 211-217 `Role_(n, ev)`: `State.role_`'s successor, owned, or `ok = false` (`ActionSpec`).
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

/-- B 211-217 `Role_(n, ev)`: `State.role_`'s successor, owned, or `ok = false` (`ActionSpec`). -/
abbrev State.Role_.spec : Prop :=
  ActionSpec (GF := GF) go!"Role_" State.role_

end spec

end HraftCheck
end EtcdGrove
end Perennial

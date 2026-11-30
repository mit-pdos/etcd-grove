/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 304 `Over(t)`: `State.over`.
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

/-- B 304 `Over(t)`: `State.over`. -/
abbrev State.Over.spec : Prop :=
  ∀ (p : Loc) (s : State) (t : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s }}
    (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"Over")) (Val #t))
  {{ RET #(s.over (sint.Z t)); True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 599-617, `Garbage`'s predicate: `State.isGarbage`, where defined.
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

/-- B 599-617, `Garbage`'s predicate: `State.isGarbage`, where defined. -/
abbrev State.isGarbage.spec : Prop :=
  ∀ (p : Loc) (s : State) (g : G.Fact) (m : Fact) (b : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      factRO g m ∗
      ⌜s.isGarbage m = .ok b⌝ }}
    (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"isGarbage")) (Val #g))
  {{ RET #b; True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

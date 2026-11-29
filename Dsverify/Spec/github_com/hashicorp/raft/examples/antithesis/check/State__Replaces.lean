/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 506-509 `Replaces(n, ev)`: `State.replaces`, where defined.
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

/-- B 506-509 `Replaces(n, ev)`: `State.replaces`, where defined. -/
abbrev State.Replaces.spec : Prop :=
  ∀ (p : Loc) (s : State) (n : Str) (e : Loc) (ev : Event) (b : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      eventRO e ev ∗
      ⌜s.Bounded ∧ s.replaces n ev = .ok b⌝ }}
    (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"Replaces")) (Val #n)) (Val #e))
  {{ RET #b; True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

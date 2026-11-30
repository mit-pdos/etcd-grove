/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 232-235 `RecordedIn(l, c, t)`: `State.recordedIn`, where defined.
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

/-- B 232-235 `RecordedIn(l, c, t)`: `State.recordedIn`, where defined. -/
abbrev State.RecordedIn.spec : Prop :=
  ∀ (p : Loc) (s : State) (ll : GoSlice) (l : List Entry) (c t : w64) (b : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      logRO ll l ∗
      ⌜s.recordedIn l (sint.Z c) (sint.Z t) = .ok b⌝ }}
    (App (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"RecordedIn")) (Val #ll)) (Val #c)) (Val #t))
  {{ RET #b; True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

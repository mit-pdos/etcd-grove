/-
Lean-first (no Rocq counterpart). #68 H1 (2026-11-29): `s.clone()`: a copy of the struct, owned, holding the same state.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Rep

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

/-- `s.clone()`: a new `*State` whose struct is a copy of `s`'s, owned (its fields are then set by
the action building a successor), holding the same Lean state (`State.clone s = s`). -/
abbrev State.clone.spec : Prop :=
  ∀ (p : Loc) (s : State),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗ stateRO p s }}
    (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"clone")) (Val #()))
  {{ (q : Loc), RET #q; stateOwn q s }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

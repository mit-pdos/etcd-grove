/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `s.clone()`: a new `*State`, a copy of `s`'s struct, owned; `s`'s points-to (read-only, or owned: an action clones the successor it builds) given back.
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

/-- `s.clone()`: a new `*State`, a copy of `s`'s struct, owned; `s`'s points-to (read-only, or owned: an action clones the successor it builds) given back. -/
abbrev State.clone.spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (g : G.State) (s : State),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      p ↦{dq} g ∗
      stateFields g s }}
    (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"clone")) (Val #()))
  {{ (q : Loc), RET #q; p ↦{dq} g ∗ stateOwn q s }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

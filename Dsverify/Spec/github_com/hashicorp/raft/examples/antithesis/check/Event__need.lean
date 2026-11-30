/-
Lean-first (no Rocq counterpart). #68 H1 (2026-11-29): `ev.need(f)`: `Event.need`.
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

/-- `ev.need(f)`: returns where the Lean's `ev.need` evaluates (the field's bit in `Has`, not in
`Bad`); elsewhere the Go panics with an `EvalError`, which the premise excludes. -/
abbrev Event.need.spec : Prop :=
  ∀ (e : Loc) (ev : Event) (f : w32),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗ eventRO e ev ∗ ⌜ev.need (uint.nat f) = .ok ()⌝ }}
    (App (Val (e @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.Event.ty @!! go!"need")) (Val #f))
  {{ RET #(); True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

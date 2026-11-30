/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `ev.e`, where present (absent or bad: an `EvalError`): `Event.e_`.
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

/-- `ev.e`, where present (absent or bad: an `EvalError`): `Event.e_`. -/
abbrev Event.e.spec : Prop :=
  ∀ (e : Loc) (ev : Event) (x : Str),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      eventRO e ev ∗
      ⌜ev.e_ = .ok x⌝ }}
    (App (Val (e @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.Event.ty @!! go!"e")) (Val #()))
  {{ RET #x; True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

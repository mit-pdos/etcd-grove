/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `ev.entry`, where present (absent or bad: an `EvalError`): `Event.entry_`.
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

/-- `ev.entry`, where present (absent or bad: an `EvalError`): `Event.entry_`. -/
abbrev Event.entry.spec : Prop :=
  ∀ (e : Loc) (ev : Event) (x : Entry),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      eventRO e ev ∗
      ⌜ev.entry_ = .ok x⌝ }}
    (App (Val (e @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.Event.ty @!! go!"entry")) (Val #()))
  {{ (g : G.Entry), RET #g; ⌜entryRel g x⌝ }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

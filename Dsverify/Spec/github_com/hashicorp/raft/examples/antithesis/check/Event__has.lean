/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): TK 49 `Has(ev, f)`: `Event.has_`.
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

/-- TK 49 `Has(ev, f)`: `Event.has_`. -/
abbrev Event.has.spec : Prop :=
  ∀ (e : Loc) (ev : Event) (f : w32),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      eventRO e ev }}
    (App (Val (e @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.Event.ty @!! go!"has")) (Val #f))
  {{ RET #(ev.has_ (uint.nat f)); True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

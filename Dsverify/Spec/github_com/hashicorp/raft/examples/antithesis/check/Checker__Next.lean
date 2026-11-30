/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): Takes the next report: `Checker.next`, where defined; a checker without a verdict within budget for the report.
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

/-- Takes the next report: `Checker.next`, where defined; a checker without a verdict within budget for the report. -/
abbrev Checker.Next.spec : Prop :=
  ∀ (p : Loc) (c : Checker) (e : Loc) (ev : Event) (c' : Checker),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      checkerOwn p c ∗
      eventRO e ev ∗
      ⌜(c.done = false → c.state.BoundedFor ev) ∧ c.next ev = .ok c'⌝ }}
    (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.Checker.ty @!! go!"Next")) (Val #e))
  {{ RET #(); checkerOwn p c' }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): The report has field `f`, of the right kind (`Event.need`; else an `EvalError`).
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

/-- The report has field `f`, of the right kind (`Event.need`; else an `EvalError`). -/
abbrev Event.need.spec : Prop :=
  ∀ (e : Loc) (ev : Event) (f : w32),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      eventRO e ev ∗
      ⌜ev.need (uint.nat f) = .ok ()⌝ }}
    (App (Val (e @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.Event.ty @!! go!"need")) (Val #f))
  {{ RET #(); True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

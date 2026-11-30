/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 623 `GC`'s guard: `State.gcDue`, where defined.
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

/-- B 623 `GC`'s guard: `State.gcDue`, where defined. -/
abbrev State.GCDue.spec : Prop :=
  ∀ (p : Loc) (s : State) (b : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      ⌜s.Bounded ∧ s.gcDue = .ok b⌝ }}
    (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"GCDue")) (Val #()))
  {{ RET #b; True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): M 190-193 `MayVote(i, c)`: `State.mayVote`.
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

/-- M 190-193 `MayVote(i, c)`: `State.mayVote`. -/
abbrev State.MayVote.spec : Prop :=
  ∀ (p : Loc) (s : State) (k : w64) (c : Str),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length⌝ }}
    (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"MayVote")) (Val #k)) (Val #c))
  {{ RET #(s.mayVote (sint.nat k) c); True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

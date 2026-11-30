/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): M 118-120 `PreVoteRequest(i, t)`: `State.preVoteRequest`.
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

/-- M 118-120 `PreVoteRequest(i, t)`: `State.preVoteRequest`. -/
abbrev State.PreVoteRequest.spec : Prop :=
  ∀ (p : Loc) (s : State) (k t : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length⌝ }}
    (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"PreVoteRequest")) (Val #k)) (Val #t))
  {{ (g : G.Fact), RET #g; factRO g (s.preVoteRequest (sint.nat k) (sint.Z t)) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

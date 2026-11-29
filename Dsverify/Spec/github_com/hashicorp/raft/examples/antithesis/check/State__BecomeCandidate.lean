/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): M 100-102 `BecomeCandidate(i)`: `State.becomeCandidate`'s successor, owned.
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

/-- M 100-102 `BecomeCandidate(i)`: `State.becomeCandidate`'s successor, owned. -/
abbrev State.BecomeCandidate.spec : Prop :=
  ∀ (p : Loc) (s : State) (k : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length⌝ }}
    (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"BecomeCandidate")) (Val #k))
  {{ (q : Loc), RET #q; stateOwn q (s.becomeCandidate (sint.nat k)) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

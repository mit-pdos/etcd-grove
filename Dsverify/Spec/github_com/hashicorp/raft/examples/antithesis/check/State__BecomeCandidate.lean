/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): M 100-102 `BecomeCandidate(i)`: `State.becomeCandidate`'s successor, owned (`NodeStepSpec`).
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

/-- M 100-102 `BecomeCandidate(i)`: `State.becomeCandidate`'s successor, owned (`NodeStepSpec`). -/
abbrev State.BecomeCandidate.spec : Prop :=
  NodeStepSpec (GF := GF) go!"BecomeCandidate" State.becomeCandidate

end spec

end HraftCheck
end EtcdGrove
end Perennial

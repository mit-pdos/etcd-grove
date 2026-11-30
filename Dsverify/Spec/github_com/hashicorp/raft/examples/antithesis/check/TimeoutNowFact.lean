/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 47 `TimeoutNowFact`: `timeoutNowFact`.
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

/-- B 47 `TimeoutNowFact`: `timeoutNowFact`. -/
abbrev TimeoutNowFact.spec : Prop :=
  ∀ (src dst : Str),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.TimeoutNowFact)) (Val #src)) (Val #dst))
  {{ (g : G.Fact), RET #g; factRO g (timeoutNowFact src dst) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

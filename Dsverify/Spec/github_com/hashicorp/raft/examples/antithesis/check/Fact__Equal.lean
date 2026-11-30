/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `f = g`: `Fact.equal`.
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

/-- `f = g`: `Fact.equal`. -/
abbrev Fact.Equal.spec : Prop :=
  ∀ (ga : G.Fact) (a : Fact) (gb : G.Fact) (b : Fact),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      factRO ga a ∗
      factRO gb b }}
    (App (Val (ga @!! github_com.hashicorp.raft.examples.antithesis.check.Fact.ty @!! go!"Equal")) (Val #gb))
  {{ RET #(a.equal b); True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

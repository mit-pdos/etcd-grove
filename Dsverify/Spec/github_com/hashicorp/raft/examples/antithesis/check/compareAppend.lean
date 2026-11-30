/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): TLC's order of append requests: `compareAppend`.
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

/-- TLC's order of append requests: `compareAppend`. -/
abbrev compareAppend.spec : Prop :=
  ∀ (ga : G.Fact) (a : Fact) (gb : G.Fact) (b : Fact),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      factRO ga a ∗
      factRO gb b }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.compareAppend)) (Val #ga)) (Val #gb))
  {{ (w : w64), RET #w; ⌜sint.Z w = compareAppend a b⌝ }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

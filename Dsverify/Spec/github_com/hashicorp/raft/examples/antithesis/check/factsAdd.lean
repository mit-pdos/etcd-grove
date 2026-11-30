/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `s \cup {f}`: `factsAdd`.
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

/-- `s \cup {f}`: `factsAdd`. -/
abbrev factsAdd.spec : Prop :=
  ∀ (sl : GoSlice) (fs : List Fact) (g : G.Fact) (f : Fact),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      factsRO sl fs ∗
      factRO g f ∗
      ⌜(fs.length : Int) + 1 < 2 ^ 63⌝ }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.factsAdd)) (Val #sl)) (Val #g))
  {{ (u : GoSlice), RET #u; factsRO u (factsAdd fs f) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

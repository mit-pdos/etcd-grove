/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `s \cup {v}`: `votesAdd`.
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

/-- `s \cup {v}`: `votesAdd`. -/
abbrev votesAdd.spec : Prop :=
  ∀ (sl : GoSlice) (vs : List VoteRec) (g : G.VoteRec) (v : VoteRec),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      votesRO sl vs ∗
      ⌜voteRel g v ∧ (vs.length : Int) + 1 < 2 ^ 63⌝ }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.votesAdd)) (Val #sl)) (Val #g))
  {{ (u : GoSlice), RET #u; votesRO u (votesAdd vs v) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

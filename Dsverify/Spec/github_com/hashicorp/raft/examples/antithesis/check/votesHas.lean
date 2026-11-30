/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `v \in s`: `votesHas`.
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

/-- `v \in s`: `votesHas`. -/
abbrev votesHas.spec : Prop :=
  ∀ (sl : GoSlice) (vs : List VoteRec) (g : G.VoteRec) (v : VoteRec),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      votesRO sl vs ∗
      ⌜voteRel g v⌝ }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.votesHas)) (Val #sl)) (Val #g))
  {{ RET #(votesHas vs v); True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

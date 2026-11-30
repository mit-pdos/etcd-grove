/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `s \ t`: `votesMinus`.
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

/-- `s \ t`: `votesMinus`. -/
abbrev votesMinus.spec : Prop :=
  ∀ (sl : GoSlice) (vs : List VoteRec) (tl : GoSlice) (ts : List VoteRec),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      votesRO sl vs ∗
      votesRO tl ts }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.votesMinus)) (Val #sl)) (Val #tl))
  {{ (u : GoSlice), RET #u; votesRO u (votesMinus vs ts) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `s \cup {v}`: `leadersAdd`.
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

/-- `s \cup {v}`: `leadersAdd`. -/
abbrev leadersAdd.spec : Prop :=
  ∀ (sl : GoSlice) (vs : List LeaderRec) (g : G.LeaderRec) (v : LeaderRec),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      leadersRO sl vs ∗
      ⌜leaderRel g v ∧ (vs.length : Int) + 1 < 2 ^ 63⌝ }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.leadersAdd)) (Val #sl)) (Val #g))
  {{ (u : GoSlice), RET #u; leadersRO u (leadersAdd vs v) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

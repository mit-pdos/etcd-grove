/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `v \in s`: `leadersHas`.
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

/-- `v \in s`: `leadersHas`. -/
abbrev leadersHas.spec : Prop :=
  ∀ (sl : GoSlice) (vs : List LeaderRec) (g : G.LeaderRec) (v : LeaderRec),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      leadersRO sl vs ∗
      ⌜leaderRel g v⌝ }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.leadersHas)) (Val #sl)) (Val #g))
  {{ RET #(leadersHas vs v); True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `a \o b`: `concat`.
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

/-- `a \o b`: `concat`. -/
abbrev Concat.spec : Prop :=
  ∀ (al : GoSlice) (a : List Entry) (bl : GoSlice) (b : List Entry),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      logRO al a ∗
      logRO bl b ∗
      ⌜(a.length : Int) + b.length < 2 ^ 63⌝ }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.Concat)) (Val #al)) (Val #bl))
  {{ (u : GoSlice), RET #u; logRO u (concat a b) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

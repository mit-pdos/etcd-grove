/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 636-638 `Matching(a, b)`: `matching`.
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

/-- B 636-638 `Matching(a, b)`: `matching`. -/
abbrev Matching.spec : Prop :=
  ∀ (al : GoSlice) (a : List Entry) (bl : GoSlice) (b : List Entry),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      logRO al a ∗
      logRO bl b ∗
      ⌜((min a.length b.length : Nat) : Int) < 2 ^ 63 - 1⌝ }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.Matching)) (Val #al)) (Val #bl))
  {{ RET #(matching a b); True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

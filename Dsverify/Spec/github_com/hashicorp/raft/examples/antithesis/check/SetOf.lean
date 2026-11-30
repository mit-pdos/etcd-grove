/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `SetOf(xs)`: the set of `xs`, `setOf`.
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

/-- `SetOf(xs)`: the set of `xs`, `setOf`. -/
abbrev SetOf.spec : Prop :=
  ∀ (sl : GoSlice) (xs : List Str),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      strsRO sl xs ∗
      ⌜(xs.length : Int) + 1 < 2 ^ 63⌝ }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.SetOf)) (Val #sl))
  {{ (u : GoSlice), RET #u; strsRO u (setOf xs) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

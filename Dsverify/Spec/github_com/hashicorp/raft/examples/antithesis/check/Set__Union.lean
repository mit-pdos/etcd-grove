/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `s \cup t`: `SSet.union`.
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

/-- `s \cup t`: `SSet.union`. -/
abbrev Set.Union.spec : Prop :=
  ∀ (sl : GoSlice) (xs : SSet) (tl : GoSlice) (ys : SSet),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      strsRO sl xs ∗
      strsRO tl ys ∗
      ⌜(xs.length : Int) + ys.length < 2 ^ 63⌝ }}
    (App (Val (sl @!! github_com.hashicorp.raft.examples.antithesis.check.Set'.ty @!! go!"Union")) (Val #tl))
  {{ (u : GoSlice), RET #u; strsRO u (xs.union ys) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

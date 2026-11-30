/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 578 `Bump(f, m, d)`: `bump` (the counts well within the Go `int`).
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

/-- B 578 `Bump(f, m, d)`: `bump` (the counts well within the Go `int`). -/
abbrev Bump.spec : Prop :=
  ∀ (sl : GoSlice) (ds : List DoneItem) (g : G.Fact) (m : Fact) (d : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      doneItemsRO sl ds ∗
      factRO g m ∗
      ⌜(∀ it ∈ ds, bigOk it.c) ∧ numOk (sint.Z d) ∧ (ds.length : Int) + 1 < 2 ^ 63⌝ }}
    (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.Bump)) (Val #sl)) (Val #g)) (Val #d))
  {{ (u : GoSlice), RET #u; doneItemsRO u (bump ds m (sint.Z d)) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

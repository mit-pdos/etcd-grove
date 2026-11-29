/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 598-617 `Garbage`: `State.garbage`, where defined.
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

/-- B 598-617 `Garbage`: `State.garbage`, where defined. -/
abbrev State.Garbage.spec : Prop :=
  ∀ (p : Loc) (s : State) (gs : List Fact),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      ⌜s.garbage = .ok gs⌝ }}
    (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"Garbage")) (Val #()))
  {{ (u : GoSlice), RET #u; factsRO u gs }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

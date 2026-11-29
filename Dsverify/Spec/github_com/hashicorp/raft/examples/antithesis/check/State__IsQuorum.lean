/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): M 71 `IsQuorum(S)`: `State.isQuorum`.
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

/-- M 71 `IsQuorum(S)`: `State.isQuorum`. -/
abbrev State.IsQuorum.spec : Prop :=
  ∀ (p : Loc) (s : State) (sl : GoSlice) (xs : SSet),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      strsRO sl xs ∗
      ⌜(xs.length : Int) < 2 ^ 61⌝ }}
    (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"IsQuorum")) (Val #sl))
  {{ RET #(s.isQuorum xs); True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

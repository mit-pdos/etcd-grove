/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): M 114-116 `UpToDate(m, i)`: `State.upToDate`.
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

/-- M 114-116 `UpToDate(m, i)`: `State.upToDate`. -/
abbrev State.UpToDate.spec : Prop :=
  ∀ (p : Loc) (s : State) (g : G.Fact) (m : Fact) (k : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      factRO g m ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length⌝ }}
    (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"UpToDate")) (Val #g)) (Val #k))
  {{ RET #(s.upToDate m (sint.nat k)); True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

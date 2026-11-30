/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): M 299-303 `PrevOk(j, m)`: `State.prevOk`, where defined.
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

/-- M 299-303 `PrevOk(j, m)`: `State.prevOk`, where defined. -/
abbrev State.PrevOk.spec : Prop :=
  ∀ (p : Loc) (s : State) (k : w64) (g : G.Fact) (m : Fact) (b : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      factRO g m ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length ∧ s.prevOk (sint.nat k) m = .ok b⌝ }}
    (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"PrevOk")) (Val #k)) (Val #g))
  {{ RET #b; True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

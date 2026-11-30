/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 444 `ApplyFollows(n, c)`: `State.applyFollows`, where defined.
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

/-- B 444 `ApplyFollows(n, c)`: `State.applyFollows`, where defined. -/
abbrev State.ApplyFollows.spec : Prop :=
  ∀ (p : Loc) (s : State) (k c : w64) (b : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length ∧ Config.Bounded s.cfg ∧ s.applyFollows (sint.nat k) (sint.Z c) = .ok b⌝ }}
    (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"ApplyFollows")) (Val #k)) (Val #c))
  {{ RET #b; True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

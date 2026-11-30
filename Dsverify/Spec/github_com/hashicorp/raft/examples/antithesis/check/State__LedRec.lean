/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 644 `LedRec(n, c)`: `State.ledRec`, where defined.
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

/-- B 644 `LedRec(n, c)`: `State.ledRec`, where defined. -/
abbrev State.LedRec.spec : Prop :=
  ∀ (p : Loc) (s : State) (k c : w64) (r : CommitRec),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length ∧ s.ledRec (sint.nat k) (sint.Z c) = .ok r⌝ }}
    (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"LedRec")) (Val #k)) (Val #c))
  {{ (g : G.CommitRec), RET #g; ⌜commitRecRel g r⌝ }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

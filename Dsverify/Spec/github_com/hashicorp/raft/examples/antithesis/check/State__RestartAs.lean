/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 110-127 `RestartAs`: `State.restartAs`, owned.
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

/-- B 110-127 `RestartAs`: `State.restartAs`, owned. -/
abbrev State.RestartAs.spec : Prop :=
  ∀ (p : Loc) (s : State) (k : w64) (up : Loc) (u : Undo) (ll : GoSlice) (l : List Entry),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      undoRO up (some u) ∗
      logRO ll l ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length ∧ (s.ledLog.length : Int) + 1 < 2 ^ 63⌝ }}
    (App (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"RestartAs")) (Val #k)) (Val #up)) (Val #ll))
  {{ (q : Loc), RET #q; stateOwn q (s.restartAs (sint.nat k) u l) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

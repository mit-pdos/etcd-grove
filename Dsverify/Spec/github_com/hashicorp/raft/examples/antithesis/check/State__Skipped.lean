/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 448 `Skipped(n, k)`: `State.skipped`, where defined.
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

/-- B 448 `Skipped(n, k)`: `State.skipped`, where defined. -/
abbrev State.Skipped.spec : Prop :=
  ∀ (p : Loc) (s : State) (k n : w64) (b : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length ∧ s.Bounded ∧ bigOk (sint.Z n) ∧ s.skipped (sint.nat k) (sint.Z n) = .ok b⌝ }}
    (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"Skipped")) (Val #k)) (Val #n))
  {{ RET #b; True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

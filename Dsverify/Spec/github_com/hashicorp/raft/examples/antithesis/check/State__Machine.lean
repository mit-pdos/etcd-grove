/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): M 382 `Machine(j, n)`: `State.machine`, where defined.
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

/-- M 382 `Machine(j, n)`: `State.machine`, where defined. -/
abbrev State.Machine.spec : Prop :=
  ∀ (p : Loc) (s : State) (k n : w64) (l : List Entry),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length ∧ s.Bounded ∧ s.machine (sint.nat k) (sint.Z n) = .ok l⌝ }}
    (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"Machine")) (Val #k)) (Val #n))
  {{ (u : GoSlice), RET #u; logRO u l }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

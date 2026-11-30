/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): M 275-278 `Acked(i, t, c)`: `State.acked`.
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

/-- M 275-278 `Acked(i, t, c)`: `State.acked`. -/
abbrev State.Acked.spec : Prop :=
  ∀ (p : Loc) (s : State) (k t c : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length ∧ Config.Bounded s.cfg⌝ }}
    (App (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"Acked")) (Val #k)) (Val #t)) (Val #c))
  {{ (u : GoSlice), RET #u; strsRO u (s.acked (sint.nat k) (sint.Z t) (sint.Z c)) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

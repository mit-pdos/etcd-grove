/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): M 310 `Confirm` for node `k`: `State.confirmAck`.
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

/-- M 310 `Confirm` for node `k`: `State.confirmAck`. -/
abbrev State.confirmAck.spec : Prop :=
  ∀ (p : Loc) (s : State) (k t last : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length⌝ }}
    (App (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"confirmAck")) (Val #k)) (Val #t)) (Val #last))
  {{ (u : GoSlice), RET #u; confirmedsRO u (s.confirmAck (sint.nat k) (sint.Z t) (sint.Z last)) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

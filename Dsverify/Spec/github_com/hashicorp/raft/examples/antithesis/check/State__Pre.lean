/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 72-75 `Pre(n)`: `State.pre`, owned (`LogDelete`, `SnapStore` set its `Keep`, `Suffix`).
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

/-- B 72-75 `Pre(n)`: `State.pre`, owned (`LogDelete`, `SnapStore` set its `Keep`, `Suffix`). -/
abbrev State.Pre.spec : Prop :=
  ∀ (p : Loc) (s : State) (k : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length⌝ }}
    (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"Pre")) (Val #k))
  {{ (u : Loc), RET #u; undoOwn u (s.pre (sint.nat k)) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

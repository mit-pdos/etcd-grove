/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 77-79 `Remember`: `State.remember`, owned (the successor `ns` and the pre-image consumed).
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

/-- B 77-79 `Remember`: `State.remember`, owned (the successor `ns` and the pre-image consumed). -/
abbrev State.Remember.spec : Prop :=
  ∀ (p : Loc) (s : State) (np : Loc) (ns : State) (k : w64) (up : Loc) (u : Undo),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      stateOwn np ns ∗
      undoOwn up u ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length ∧ ns.cfg = s.cfg⌝ }}
    (App (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"Remember")) (Val #np)) (Val #k)) (Val #up))
  {{ (q : Loc), RET #q; stateOwn q (s.remember ns (sint.nat k) u) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 92 `JunkAt(n)`: `State.junkAt`.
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

/-- B 92 `JunkAt(n)`: `State.junkAt`. -/
abbrev State.JunkAt.spec : Prop :=
  ∀ (p : Loc) (s : State) (k : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length ∧ bigOk (s.junk[sint.nat k]!)⌝ }}
    (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"JunkAt")) (Val #k))
  {{ (w : w64), RET #w; ⌜sint.Z w = s.junkAt (sint.nat k)⌝ }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

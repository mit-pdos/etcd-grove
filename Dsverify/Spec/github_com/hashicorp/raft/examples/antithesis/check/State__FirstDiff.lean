/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 512-515 `FirstDiff(n, m)`: `State.firstDiff`, where defined.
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

/-- B 512-515 `FirstDiff(n, m)`: `State.firstDiff`, where defined. -/
abbrev State.FirstDiff.spec : Prop :=
  ∀ (p : Loc) (s : State) (k : w64) (g : G.Fact) (m : Fact) (x : Int),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      factRO g m ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length ∧ (m.entries.length : Int) < numBound ∧ s.firstDiff (sint.nat k) m = .ok x⌝ }}
    (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"FirstDiff")) (Val #k)) (Val #g))
  {{ (w : w64), RET #w; ⌜sint.Z w = x⌝ }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

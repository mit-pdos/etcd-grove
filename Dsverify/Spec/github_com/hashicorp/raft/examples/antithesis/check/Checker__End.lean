/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): The verdict once the stream has ended: `Checker.finish`, where defined (the `GC` steps due taken: the checker moves on).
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

/-- The verdict once the stream has ended: `Checker.finish`, where defined (the `GC` steps due taken: the checker moves on). -/
abbrev Checker.End.spec : Prop :=
  ∀ (p : Loc) (c : Checker) (v : Verdict),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      checkerOwn p c ∗
      ⌜(c.done = false → c.state.Bounded) ∧ c.finish = .ok v⌝ }}
    (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.Checker.ty @!! go!"End")) (Val #()))
  {{ (r : G.Verdict), RET #r; verdictRO r v ∗ ∃ c', checkerOwn p c' }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

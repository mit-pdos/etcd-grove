/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): The position of server `n`, where it is one (elsewhere: an `EvalError`): `State.idx`.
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

/-- The position of server `n`, where it is one (elsewhere: an `EvalError`): `State.idx`. -/
abbrev State.idx.spec : Prop :=
  ∀ (p : Loc) (s : State) (n : Str) (k : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      ⌜s.idx n = .ok k⌝ }}
    (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"idx")) (Val #n))
  {{ (w : w64), RET #w; ⌜sint.Z w = k ∧ k < s.cfg.server.length⌝ }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

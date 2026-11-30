/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): The position of `n` in `Cfg.Server`, `-1` if none: `State.pos`.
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

/-- The position of `n` in `Cfg.Server`, `-1` if none: `State.pos`. -/
abbrev State.pos.spec : Prop :=
  ∀ (p : Loc) (s : State) (n : Str),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s }}
    (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"pos")) (Val #n))
  {{ (w : w64), RET #w; ⌜sint.Z w = s.pos n⌝ }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

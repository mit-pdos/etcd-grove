/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): The value as a string: `Scalar.str_`, where it is one (a number: an `EvalError`).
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

/-- The value as a string: `Scalar.str_`, where it is one (a number: an `EvalError`). -/
abbrev Scalar.str.spec : Prop :=
  ∀ (g : G.Scalar) (v : Scalar) (x : Str),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      ⌜scalarRel g v ∧ v.str_ = .ok x⌝ }}
    (App (Val (g @!! github_com.hashicorp.raft.examples.antithesis.check.Scalar.ty @!! go!"str")) (Val #()))
  {{ RET #x; True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): The value as a number: `Scalar.int_`, where it is one (a string: an `EvalError`).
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

/-- The value as a number: `Scalar.int_`, where it is one (a string: an `EvalError`). -/
abbrev Scalar.int.spec : Prop :=
  ∀ (g : G.Scalar) (v : Scalar) (x : Int),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      ⌜scalarRel g v ∧ v.int_ = .ok x⌝ }}
    (App (Val (g @!! github_com.hashicorp.raft.examples.antithesis.check.Scalar.ty @!! go!"int")) (Val #()))
  {{ (w : w64), RET #w; ⌜sint.Z w = x⌝ }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

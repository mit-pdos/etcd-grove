/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `r.success`, where present (absent or bad: an `EvalError`): `Resp.success_`.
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

/-- `r.success`, where present (absent or bad: an `EvalError`): `Resp.success_`. -/
abbrev Resp.success.spec : Prop :=
  ∀ (rp : Loc) (r : Resp) (x : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      respPtrRO rp r ∗
      ⌜r.success_ = .ok x⌝ }}
    (App (Val (rp @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.Resp.ty @!! go!"success")) (Val #()))
  {{ RET #x; True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

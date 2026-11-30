/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `r.prevLogTerm`, where present (absent or bad: an `EvalError`): `Req.prevLogTerm_`.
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

/-- `r.prevLogTerm`, where present (absent or bad: an `EvalError`): `Req.prevLogTerm_`. -/
abbrev Req.prevLogTerm.spec : Prop :=
  ∀ (rp : Loc) (r : Req) (x : Int),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      reqPtrRO rp r ∗
      ⌜r.prevLogTerm_ = .ok x⌝ }}
    (App (Val (rp @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.Req.ty @!! go!"prevLogTerm")) (Val #()))
  {{ (w : w64), RET #w; ⌜sint.Z w = x⌝ }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

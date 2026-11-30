/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `f[t]`: `TermFn.get`, where defined (elsewhere: an `EvalError`).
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

/-- `f[t]`: `TermFn.get`, where defined (elsewhere: an `EvalError`). -/
abbrev TermInts.Get.spec : Prop :=
  ∀ (sl : GoSlice) (f : TermFn (Int)) (t : w64) (x : Int),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      termIntsRO sl f ∗
      ⌜f.get (sint.Z t) = .ok x⌝ }}
    (App (Val (sl @!! github_com.hashicorp.raft.examples.antithesis.check.TermInts.ty @!! go!"Get")) (Val #t))
  {{ (w : w64), RET #w; ⌜sint.Z w = x⌝ }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

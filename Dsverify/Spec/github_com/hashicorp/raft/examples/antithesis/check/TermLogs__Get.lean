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
abbrev TermLogs.Get.spec : Prop :=
  ∀ (sl : GoSlice) (f : TermFn (List Entry)) (t : w64) (x : List Entry),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      termLogsRO sl f ∗
      ⌜f.get (sint.Z t) = .ok x⌝ }}
    (App (Val (sl @!! github_com.hashicorp.raft.examples.antithesis.check.TermLogs.ty @!! go!"Get")) (Val #t))
  {{ (u : GoSlice), RET #u; logRO u x }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

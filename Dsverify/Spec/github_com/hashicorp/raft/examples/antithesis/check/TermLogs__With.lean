/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): M 221 `WithLed(t, l)`: `TermFn.with`.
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

/-- M 221 `WithLed(t, l)`: `TermFn.with`. -/
abbrev TermLogs.With.spec : Prop :=
  ∀ (sl : GoSlice) (f : TermFn (List Entry)) (t : w64) (vl : GoSlice) (v : List Entry),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      termLogsRO sl f ∗
      logRO vl v ∗
      ⌜(f.length : Int) + 1 < 2 ^ 63⌝ }}
    (App (App (Val (sl @!! github_com.hashicorp.raft.examples.antithesis.check.TermLogs.ty @!! go!"With")) (Val #t)) (Val #vl))
  {{ (u : GoSlice), RET #u; termLogsRO u (f.with (sint.Z t) v) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

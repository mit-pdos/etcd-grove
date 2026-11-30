/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `t \in DOMAIN f`: `TermFn.has`.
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

/-- `t \in DOMAIN f`: `TermFn.has`. -/
abbrev TermLogs.Has.spec : Prop :=
  ∀ (sl : GoSlice) (f : TermFn (List Entry)) (t : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      termLogsRO sl f }}
    (App (Val (sl @!! github_com.hashicorp.raft.examples.antithesis.check.TermLogs.ty @!! go!"Has")) (Val #t))
  {{ RET #(f.has (sint.Z t)); True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial

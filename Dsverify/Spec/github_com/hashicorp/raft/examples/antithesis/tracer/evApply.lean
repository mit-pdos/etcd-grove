/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.evApply`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.Defs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace github_com.hashicorp.raft.examples.antithesis.tracer 

/-- `evApply(index, e, commit)` of an entry holding `x` (`evApplyV`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.evApply.spec : Prop :=
  ∀ (index : w64) (e : G.Entry) (commit : w64) (x : Entry),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ ⌜entryRel e x⌝ }}
    (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.tracer.evApply)) (Val #index)) (Val #e)) (Val #commit))
  {{ (p : Loc), RET #p; eventOwn p (evApplyV index x commit) }}

end spec

end Perennial

/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.entryOf`'s spec.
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

/-- `entryOf(l)` of a `*raft.Log` holding the protocol entry `e` (at any index): the reported entry
`entOf e`. -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.entryOf.spec : Prop :=
  ∀ (l : Loc) (k : Nat) (e : github_com.hashicorp.raft.proto.Entry),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ github_com.hashicorp.raft.logPtr l k e }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.tracer.entryOf)) (Val #l))
  {{ (g : G.Entry), RET #g; ⌜entryRel g (entOf e)⌝ }}

end spec

end Perennial

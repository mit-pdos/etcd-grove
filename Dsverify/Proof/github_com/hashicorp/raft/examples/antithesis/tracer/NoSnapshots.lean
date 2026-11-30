/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.NoSnapshots`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.NoSnapshots

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace 

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]

set_option goose.wp.extras true

theorem NoSnapshots.wp_proof : NoSnapshots.spec (GF := GF) := by
  wp_start as -
  wp_auto
  wp_alloc p as Hp
  try wp_auto
  iapply HΦ; itrivial

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial

/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `antithesis.DefaultTiming`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.DefaultTiming

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace hraft_ant

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.Assumptions]

set_option goose.wp.extras true

theorem DefaultTiming.wp_proof : DefaultTiming.spec (GF := GF) := by
  wp_start as -
  wp_auto
  rw [show hraft_ant.defaultTiming = ⟨W64 300 * W64 1000000, W64 50 * W64 1000000⟩ from rfl]
  iapply HΦ; itrivial

end proof

end github_com.hashicorp.raft.examples.antithesis

end Perennial

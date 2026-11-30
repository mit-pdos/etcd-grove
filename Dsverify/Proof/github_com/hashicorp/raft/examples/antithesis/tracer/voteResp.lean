/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.voteResp`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.voteResp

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

theorem voteResp.wp_proof : voteResp.spec (GF := GF) := by
  intro term granted
  wp_start as -
  wp_auto
  iapply HΦ
  ipureintro
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | decide

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial

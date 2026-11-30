/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.Name`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Name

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

theorem Name.wp_proof : Name.spec (GF := GF) := by
  intro s
  wp_start as -
  wp_auto
  wp_if_destruct
  · rw [show nameV [] = [] by rfl]
    iapply HΦ; itrivial
  · rw [show nameV s = go!"raft" ++ s by unfold nameV; simp [Hif]]
    iapply HΦ; itrivial

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial

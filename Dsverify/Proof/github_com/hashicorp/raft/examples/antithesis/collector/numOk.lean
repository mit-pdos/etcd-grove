/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `collector.numOk`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.collector.numOk

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.collector

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.collector.Assumptions]

set_option goose.wp.extras true

theorem numOk.wp_proof : numOk.spec (GF := GF) := by
  intro x
  wp_start as -
  wp_auto
  all_goals (repeat (first | wp_if_destruct | wp_auto))
  all_goals (first
    | (rw [show decide (EtcdGrove.HraftCheck.numOk (sint.Z x)) = true by
          apply decide_eq_true; unfold EtcdGrove.HraftCheck.numOk EtcdGrove.HraftCheck.numBound; constructor <;> word]
       iapply HΦ; itrivial)
    | (rw [show decide (EtcdGrove.HraftCheck.numOk (sint.Z x)) = false by
          apply decide_eq_false; unfold EtcdGrove.HraftCheck.numOk EtcdGrove.HraftCheck.numBound; intro h; word]
       iapply HΦ; itrivial))

end proof

end github_com.hashicorp.raft.examples.antithesis.collector

end Perennial

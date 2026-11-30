/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.isHeartbeat`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.isHeartbeat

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

theorem isHeartbeat.wp_proof : isHeartbeat.spec (GF := GF) := by
  intro a dq rq
  wp_start as Ha
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ha
  iStructNamed Ha
  (try (irename : ("_" ∷ True : IProp GF) => Hjunk; iclear Hjunk))
  wp_auto
  all_goals (repeat (first | (wp_if_destruct <;> try wp_auto) | wp_auto))
  all_goals (try (simp only [← decide_not]))
  all_goals (repeat (first | (wp_if_destruct <;> try wp_auto) | wp_auto))
  all_goals (try (simp only [← decide_not]))
  all_goals (repeat wp_if_destruct)
  all_goals (
    ihave Ha : (a ↦{dq} rq : IProp GF) $$ [RPCHeader Term Leader PrevLogEntry PrevLogTerm Entries LeaderCommitIndex]
    · iapply typedPointsto_combine _ _ _ Hnn; simp only [TypedPointsto.typedPointstoDef]; iframe
    iapply HΦ; iframe Ha; ipureintro)
  all_goals (simp_all [isHbV])

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial

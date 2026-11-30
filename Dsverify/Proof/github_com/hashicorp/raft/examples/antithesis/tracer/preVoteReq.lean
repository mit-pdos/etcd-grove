/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.preVoteReq`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.preVoteReq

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

theorem preVoteReq.wp_proof : preVoteReq.spec (GF := GF) := by
  intro a dq rq
  wp_start as Ha
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Ha
  iStructNamed Ha
  (try (irename : ("_" ∷ True : IProp GF) => Hjunk; iclear Hjunk))
  wp_auto
  ihave Ha : (a ↦{dq} rq : IProp GF) $$ [RPCHeader Term LastLogIndex LastLogTerm]
  · iapply typedPointsto_combine _ _ _ Hnn; simp only [TypedPointsto.typedPointstoDef]; iframe
  iapply HΦ
  iframe Ha
  iunfold reqRO
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | decide
  try dsimp only [rvReqV, pvReqV]
  iapply logRO_nil'

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial

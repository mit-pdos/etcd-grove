/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.appendResp`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.appendResp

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

theorem appendResp.wp_proof : appendResp.spec (GF := GF) := by
  intro r dq rp
  wp_start as Hr
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hr
  iStructNamed Hr
  (try (irename : ("_" ∷ True : IProp GF) => Hjunk; iclear Hjunk))
  wp_auto
  ihave Hr : (r ↦{dq} rp : IProp GF) $$ [RPCHeader Term LastLog Success NoRetryBackoff]
  · iapply typedPointsto_combine _ _ _ Hnn; simp only [TypedPointsto.typedPointstoDef]; iframe
  iapply HΦ
  iframe Hr
  ipureintro
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | decide

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial

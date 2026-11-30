/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.evSend`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evSend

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

set_option linter.unreachableTactic false in
theorem evSend.wp_proof : evSend.spec (GF := GF) := by
  intro kind peer req r
  wp_start as #Hq
  wp_auto
  iapply HΦ
  iunfold eventOwn
  iunfold eventAt
  iexists _
  iframe
  isplitr
  · ipureintro
    unfold eventRel
    simp only [scalarRel, respRel, entryRel]
    (repeat' apply And.intro) <;> first | assumption | rfl | decide | (simp; done)
  isplitr
  · try dsimp only [evSendV]
    iapply logRO_nil'
  try dsimp only [evSendV]
  iexact Hq

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial

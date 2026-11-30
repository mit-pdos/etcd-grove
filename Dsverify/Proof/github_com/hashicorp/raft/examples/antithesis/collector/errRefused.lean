/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `collector.errRefused`'s proof: `errors.New`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.collector.errRefused
public import Perennial.Proof.errors.NewVar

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

theorem errRefused.wp_proof : errRefused.spec (GF := GF) := by
  wp_start as -
  wp_auto
  wp_apply errors.wp_New_errorString as %x ⟨-, #HE⟩
  try wp_auto
  iapply HΦ
  unfold newErr refusedMsg
  iexists x
  iframe HE
  ipureintro; rfl

end proof

end github_com.hashicorp.raft.examples.antithesis.collector

end Perennial

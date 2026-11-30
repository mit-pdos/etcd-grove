/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.typeName`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.typeName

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

theorem typeName.wp_proof : typeName.spec (GF := GF) := by
  intro t
  wp_start as -
  wp_auto
  wp_if_destruct
  · rw [show typeNameV (uint.nat (W8 0)) = go!"command" by rfl]; iapply HΦ; itrivial
  wp_if_destruct
  · rw [show typeNameV (uint.nat (W8 1)) = go!"noop" by rfl]; iapply HΦ; itrivial
  wp_if_destruct
  · rw [show typeNameV (uint.nat (W8 4)) = go!"barrier" by rfl]; iapply HΦ; itrivial
  wp_if_destruct
  · rw [show typeNameV (uint.nat (W8 5)) = go!"config" by rfl]; iapply HΦ; itrivial
  wp_if_destruct
  · rw [show typeNameV (uint.nat (W8 2)) = go!"addpeerdeprecated" by rfl]; iapply HΦ; itrivial
  wp_if_destruct
  · rw [show typeNameV (uint.nat (W8 3)) = go!"removepeerdeprecated" by rfl]; iapply HΦ; itrivial
  have h0 : uint.nat t ≠ 0 := by intro h; word
  have h1 : uint.nat t ≠ 1 := by intro h; word
  have h2 : uint.nat t ≠ 2 := by intro h; word
  have h3 : uint.nat t ≠ 3 := by intro h; word
  have h4 : uint.nat t ≠ 4 := by intro h; word
  have h5 : uint.nat t ≠ 5 := by intro h; word
  rw [show typeNameV (uint.nat t) = go!"unknown" by simp only [typeNameV, h0, h1, h2, h3, h4, h5, ↓reduceIte]]
  iapply HΦ; itrivial

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial

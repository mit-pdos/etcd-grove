/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.roleName`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.roleName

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

theorem roleName.wp_proof : roleName.spec (GF := GF) := by
  intro st
  wp_start as -
  wp_auto
  wp_if_destruct
  · rw [show roleNameV (uint.nat (W32 0)) = go!"follower" by rfl]; iapply HΦ; itrivial
  wp_if_destruct
  · rw [show roleNameV (uint.nat (W32 1)) = go!"candidate" by rfl]; iapply HΦ; itrivial
  wp_if_destruct
  · rw [show roleNameV (uint.nat (W32 2)) = go!"leader" by rfl]; iapply HΦ; itrivial
  wp_if_destruct
  · rw [show roleNameV (uint.nat (W32 3)) = go!"shutdown" by rfl]; iapply HΦ; itrivial
  have h0 : uint.nat st ≠ 0 := by intro h; word
  have h1 : uint.nat st ≠ 1 := by intro h; word
  have h2 : uint.nat st ≠ 2 := by intro h; word
  have h3 : uint.nat st ≠ 3 := by intro h; word
  rw [show roleNameV (uint.nat st) = go!"unknown" by simp only [roleNameV, h0, h1, h2, h3, ↓reduceIte]]
  iapply HΦ; itrivial

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial

/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.entryOf`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.entryOf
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

theorem entryOf.wp_proof (wp_typeName : typeName.spec (GF := GF)) : entryOf.spec (GF := GF) := by
  intro l k e
  wp_start as #Hl
  iunfold github_com.hashicorp.raft.logPtr at Hl
  icases Hl with ⟨%lv, #Hlv, #His⟩
  iunfold github_com.hashicorp.raft.logIs at His
  icases His with ⟨%Hf, #Hd, -⟩
  obtain ⟨hk, ht, hty⟩ := Hf
  iStructNamed Hlv
  wp_auto
  wp_if_destruct
  · wp_apply wp_bytes_to_string $$ Hd as -
    try wp_auto
    wp_apply wp_typeName
    try wp_auto
    iapply HΦ
    ipureintro
    refine ⟨?_, ?_, ?_⟩
    · simp only [entOf]; rw [← ht]; simp
    · simp only [entOf]; rw [hty]
    · have : e.kind = 0 := by rw [← hty]; word
      simp only [entOf, this, ↓reduceIte]
  · wp_apply wp_typeName
    try wp_auto
    iapply HΦ
    ipureintro
    refine ⟨?_, ?_, ?_⟩
    · simp only [entOf]; rw [← ht]; simp
    · simp only [entOf]; rw [hty]
    · have : e.kind ≠ 0 := by rw [← hty]; intro h; apply Hif; word
      simp only [entOf, this, ↓reduceIte]

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial

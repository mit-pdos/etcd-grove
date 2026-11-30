/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `Installable`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Installable
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

theorem Installable.wp_proof : Installable.spec (GF := GF) (hG := hG) := by
  intro g m
  wp_start as #Hm
  iunfold factRO at Hm
  icases Hm with ⟨%Hr, #Hl⟩
  ihave %Hll := logRO_len g.Entries' m.entries $$ Hl
  obtain ⟨h1, -, -, -, -, -, h7, -, h9, -⟩ := Hr
  have key : installable m = (decide (g.Type' = go!"append") && decide (g.PrevLogIndex' = W64 0) &&
      decide (sint.Z (W64 1) ≤ sint.Z g.Entries'.len) && decide (sint.Z g.Entries'.len ≤ sint.Z g.Commit')) := by
    unfold installable
    rw [h1, Hll, h9, show sint.Z (W64 1) = 1 from rfl]
    have : (m.prevLogIndex == 0) = decide (g.PrevLogIndex' = W64 0) := by
      rw [← h7]; cases h : decide (g.PrevLogIndex' = W64 0) <;> simp_all <;> word
    rw [this]
    have he : decide (m.entries.length ≥ 1) = decide (1 ≤ (m.entries.length : Int)) :=
      decide_eq_decide.2 (by omega)
    have hc : decide (m.commit ≥ (m.entries.length : Int)) = decide ((m.entries.length : Int) ≤ m.commit) :=
      decide_eq_decide.2 (by omega)
    rw [← decide_eq_beq', he, hc]
  rw [key]
  wp_auto
  wp_if_destruct
  · have hA := Hif
    try wp_auto
    wp_if_destruct
    · have hB := Hif
      try wp_auto
      wp_if_destruct
      · have hC := Hif
        try wp_auto
        simp only [hA, hB, hC, _root_.decide_true, Bool.true_and]
        iapply HΦ; ipureintro; trivial
      · have hC := Hif
        try wp_auto
        simp only [hA, hB, hC, _root_.decide_true, _root_.decide_false, Bool.true_and, Bool.false_and]
        iapply HΦ; ipureintro; trivial
    · have hB := Hif
      try wp_auto
      simp only [hB, _root_.decide_false, Bool.and_false, Bool.false_and]
      iapply HΦ; ipureintro; trivial
  · have hA := Hif
    try wp_auto
    simp only [hA, _root_.decide_false, Bool.false_and]
    iapply HΦ; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial

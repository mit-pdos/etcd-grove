/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): the proof of `State.GCDue`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__GCDue
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Garbage
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__StaleLed
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.GCLaws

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

theorem State.GCDue.wp_proof
    (wp_Garbage : State.Garbage.spec (GF := GF) (hG := hG))
    (wp_StaleLed : State.StaleLed.spec (GF := GF) (hG := hG)) :
    State.GCDue.spec (GF := GF) (hG := hG) := by
  intro p s b
  wp_start as ⟨#Hs, %Hbd, %Ho⟩
  unfold State.gcDue at Ho
  obtain ⟨x, hx, hxb, hxf⟩ := orM_ok Ho
  obtain ⟨gs, hgs, hx⟩ := bind_ok hx
  simp only [pure_ok, Except.ok.injEq] at hx
  subst hx
  wp_auto
  wp_apply wp_Garbage p s gs $$ [Hs] as %u #Hu
  · iframe Hs; ipureintro; exact hgs
  ihave %Hul := factsRO_len _ _ $$ Hu
  try wp_auto
  have h32 : sint.Z (W64 32) = 32 := rfl
  wp_if_destruct
  · have hb : b = true := hxb (by rw [decide_eq_true_iff]; unfold gcBatch; omega)
    subst hb
    try wp_auto
    iapply HΦ; ipureintro; trivial
  · have hf : decide (gs.length ≥ gcBatch) = false := by rw [decide_eq_false_iff_not]; unfold gcBatch; omega
    have hb := hxf hf
    simp only [pure_ok, Except.ok.injEq] at hb
    subst hb
    try wp_auto
    wp_apply wp_StaleLed p s $$ [Hs] as %v #Hv
    · iframe Hs; ipureintro; exact Hbd
    ihave %Hvl := intsRO_len _ _ $$ Hv
    try wp_auto
    have he : (!decide (v.len = W64 0)) = (s.staleLed.length != 0) := by
      by_cases h0 : v.len = W64 0
      · rw [decide_eq_true h0]; rw [h0, sint_zero] at Hvl
        have : s.staleLed.length = 0 := by omega
        rw [this]; rfl
      · rw [decide_eq_false h0]
        have : s.staleLed.length ≠ 0 := fun h => h0 (by rw [h] at Hvl; word)
        simp [this]
    rw [he]
    iapply HΦ; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial

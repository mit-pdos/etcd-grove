/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.UpToDate`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__UpToDate
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LastTerm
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

theorem State.UpToDate.wp_proof (wp_LastTerm : State.LastTerm.spec (GF := GF) (hG := hG)) :
    State.UpToDate.spec (GF := GF) (hG := hG) := by
  intro p s gm m i
  wp_start as ⟨#Hs, #Hm, %Hi⟩
  obtain ⟨Hi0, Hi1⟩ := Hi
  ihave #Hs' := Hs
  iunfold stateRO at Hs'
  iNamed Hs'
  iNamed Hf
  iStructNamed Hp
  icases logsRO_at g.Log' s.log i ⟨Hi0, by rw [HWf.len_log]; exact Hi1⟩ $$ HLog with ⟨%v, #Hva, #Hv⟩
  ihave %Hvl := logRO_len v _ $$ Hv
  iunfold factRO at Hm
  icases Hm with ⟨%Hr, -⟩
  obtain ⟨_, _, _, _, Hli, Hlt, _⟩ := Hr
  wp_auto
  wp_apply wp_LastTerm p s i $$ [Hs] as %w %Hw
  · iframe Hs; ipureintro; exact ⟨Hi0, Hi1⟩
  try wp_auto
  wp_if_destruct
  · try wp_auto
    have : s.upToDate m (sint.nat i) = true := by
      unfold State.upToDate; simp only [Bool.or_eq_true, decide_eq_true_eq]; left; omega
    rw [this]
    iapply HΦ; ipureintro; trivial
  · wp_apply wp_LastTerm p s i $$ [Hs] as %w' %Hw'
    · iframe Hs; ipureintro; exact ⟨Hi0, Hi1⟩
    have hww : w' = w := by have := Hw'.trans Hw.symm; word
    subst hww
    try wp_auto
    wp_if_destruct
    · wp_apply wp_load_at _ _ v Hi0 $$ [Hva]
      · iexact Hva
      try iintro -
      try wp_auto
      have : decide (sint.Z v.len ≤ sint.Z gm.LastLogIndex') = s.upToDate m (sint.nat i) := by
        unfold State.upToDate
        have : m.lastLogTerm = s.lastTerm (sint.nat i) := by rw [← Hlt, ← Hw']
        rw [this]
        simp
        rw [List.getElem!_eq_getElem?_getD] at Hvl
        omega
      rw [this]
      iapply HΦ; ipureintro; trivial
    · try wp_auto
      have : s.upToDate m (sint.nat i) = false := by
        unfold State.upToDate
        have h1 : m.lastLogTerm ≠ s.lastTerm (sint.nat i) := by
          intro h; apply Hif; rw [sint_eq_iff]; omega
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨by omega, Or.inl h1⟩
      rw [this]
      iapply HΦ; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial

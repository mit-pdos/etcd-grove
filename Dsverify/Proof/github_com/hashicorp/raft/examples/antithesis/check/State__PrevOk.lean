/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.PrevOk`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__PrevOk
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.At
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

theorem State.PrevOk.wp_proof (wp_At : At.spec (GF := GF) (hG := hG)) :
    State.PrevOk.spec (GF := GF) (hG := hG) := by
  intro p s j gm m b
  wp_start as ⟨#Hs, #Hm, %Hj⟩
  obtain ⟨Hj0, Hj1, Hb⟩ := Hj
  ihave #Hs' := Hs
  iunfold stateRO at Hs'
  iNamed Hs'
  iNamed Hf
  iStructNamed Hp
  icases logsRO_at g.Log' s.log j ⟨Hj0, by rw [HWf.len_log]; exact Hj1⟩ $$ HLog with ⟨%v, #Hva, #Hv⟩
  ihave %Hvl := logRO_len v _ $$ Hv
  iunfold factRO at Hm
  icases Hm with ⟨%Hmf, -⟩
  obtain ⟨_, _, _, _, _, _, Hpi, Hpt, _⟩ := Hmf
  unfold State.prevOk at Hb
  wp_auto
  wp_if_destruct
  · try wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [← Hpi, Hif]; rfl))] at Hb
    cases Except.ok.inj Hb
    iapply HΦ; ipureintro; trivial
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by
      rw [← Hpi, beq_iff_eq]; intro h; apply Hif; word))] at Hb
    wp_apply wp_load_at _ _ v Hj0 $$ [Hva]
    · iexact Hva
    try iintro -
    try wp_auto
    wp_if_destruct
    · rw [show (pure (decide (m.prevLogIndex ≤ (s.log[sint.nat j]!.length : Int))) : EvalM Bool) = .ok true from by
        rw [decide_eq_true (by rw [← Hpi, ← Hvl]; exact Hif)]; rfl, andM_ok_true] at Hb
      cases hx : atE s.log[sint.nat j]! m.prevLogIndex with
      | error _ => rw [hx] at Hb; cases Hb
      | ok x =>
      rw [hx] at Hb
      wp_apply wp_load_at _ _ v Hj0 $$ [Hva]
      · iexact Hva
      try iintro -
      try wp_auto
      wp_apply wp_At v _ gm.PrevLogIndex' x $$ [Hv] as %e %Hex
      · iframe Hv; ipureintro; rw [Hpi]; exact hx
      try wp_auto
      have : decide (e.Term' = gm.PrevLogTerm') = b := by
        rw [← Except.ok.inj Hb]
        by_cases h : e.Term' = gm.PrevLogTerm'
        · rw [decide_eq_true h]; symm; rw [beq_iff_eq, ← Hex.1, ← Hpt, h]
        · rw [decide_eq_false h]; symm; rw [beq_eq_false_iff_ne, ← Hex.1, ← Hpt]; intro h'; apply h; word
      rw [this]
      iapply HΦ; ipureintro; trivial
    · rw [show (pure (decide (m.prevLogIndex ≤ (s.log[sint.nat j]!.length : Int))) : EvalM Bool) = .ok false from by
        rw [decide_eq_false (by rw [← Hpi, ← Hvl]; exact Hif)]; rfl, andM_ok_false] at Hb
      cases Except.ok.inj Hb
      iapply HΦ; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial

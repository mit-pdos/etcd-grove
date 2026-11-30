/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.HasFirst`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__HasFirst
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.At
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.RaftOpLaws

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

theorem State.HasFirst.wp_proof (wp_At : At.spec (GF := GF) (hG := hG)) :
    State.HasFirst.spec (GF := GF) (hG := hG) := by
  intro p s k gm m n b
  wp_start as ⟨#Hs, #Hm, %H⟩
  obtain ⟨Hk0, Hk1, Hpb, Hnb, Hb⟩ := H
  unfold bigOk at Hpb Hnb
  ihave #Hs' := Hs
  iunfold stateRO at Hs'
  iNamed Hs'
  iNamed Hf
  iStructNamed Hp
  icases logsRO_at g.Log' s.log k ⟨Hk0, by rw [HWf.len_log]; exact Hk1⟩ $$ HLog with ⟨%v, #Hva, #Hv⟩
  ihave %Hvl := logRO_len v _ $$ Hv
  iunfold factRO at Hm
  icases Hm with ⟨%Hmf, #Hme⟩
  obtain ⟨_, _, _, _, _, _, Hpi, _⟩ := Hmf
  rw [hasFirst_eq] at Hb
  wp_auto
  ihave IH : iprop(∃ (qv : w64),
      "q" ∷ q_ptr ↦ qv ∗
      "%Hq" ∷ ⌜1 ≤ sint.Z qv ∧ sint.Z qv ≤ max (sint.Z n) 0 + 1 ∧
        s.hasFirstLoop (sint.nat k) m ((hasFirstQs (sint.Z n)).drop (sint.Z qv - 1).toNat) = .ok b⌝) $$ [q]
  · iexists _
    iframe
    ipureintro
    exact ⟨by word, by have := sint_one; omega, Hb⟩
  wp_for IH
  obtain ⟨hq1, hq2, hqb⟩ := Hq
  wp_if_destruct
  · rw [hasFirstQs_drop _ _ hq1 Hif] at hqb
    simp only [State.hasFirstLoop] at hqb
    have hsum : sint.Z (gm.PrevLogIndex' + qv) = m.prevLogIndex + sint.Z qv := by
      rw [← Hpi]; word
    wp_apply wp_load_at _ _ v Hk0 $$ [Hva]
    · iexact Hva
    try iintro -
    try wp_auto
    rw [hsum, Hvl]
    by_cases hc : m.prevLogIndex + sint.Z qv ≤ (s.log[sint.nat k]!.length : Int)
    · rw [decide_eq_true hc] at hqb ⊢
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hqb
      cases hx1 : atE s.log[sint.nat k]! (m.prevLogIndex + sint.Z qv) with
      | error _ => rw [hx1] at hqb; cases hqb
      | ok x1 =>
      cases hx2 : atE m.entries (sint.Z qv) with
      | error _ => rw [hx1, hx2] at hqb; cases hqb
      | ok x2 =>
      rw [hx1, hx2] at hqb
      simp only [ok_bind] at hqb
      try wp_auto
      wp_apply wp_load_at _ _ v Hk0 $$ [Hva]
      · iexact Hva
      try iintro -
      try wp_auto
      wp_apply wp_At v _ (gm.PrevLogIndex' + qv) x1 $$ [Hv] as %e1 %He1
      · iframe Hv; ipureintro; rw [hsum]; exact hx1
      try wp_auto
      wp_apply wp_At gm.Entries' _ qv x2 $$ [Hme] as %e2 %He2
      · iframe Hme; ipureintro; exact hx2
      try wp_auto
      by_cases ht : x1.term = x2.term
      · have : e1.Term' = e2.Term' := by rw [sint_eq_iff, He1.1, He2.1]; exact ht
        rw [decide_eq_true this]
        rw [show (x1.term != x2.term) = false from by simp [ht]] at hqb
        simp only [Bool.false_eq_true, ↓reduceIte] at hqb
        try wp_auto
        wp_for_post
        iframe
        iexists _
        iframe
        ipureintro
        have hq' : sint.Z (qv + W64 1) = sint.Z qv + 1 := by clear hqb; word
        refine ⟨by omega, by omega, ?_⟩
        rw [hq']
        exact hqb
      · have : ¬ e1.Term' = e2.Term' := by
          intro h; apply ht; rw [← He1.1, ← He2.1, h]
        rw [decide_eq_false this]
        rw [show (x1.term != x2.term) = true from by simp [ht]] at hqb
        simp only [↓reduceIte] at hqb
        cases hqb
        try wp_auto
        wp_for_post
        try wp_auto
        iapply HΦ; ipureintro; trivial
    · rw [decide_eq_false hc] at hqb ⊢
      simp only [Bool.not_false, ↓reduceIte] at hqb
      cases hqb
      try wp_auto
      wp_for_post
      try wp_auto
      iapply HΦ; ipureintro; trivial
  · rw [hasFirstQs_drop_end _ _ hq1 (by omega) hq2] at hqb
    simp only [State.hasFirstLoop] at hqb
    cases hqb
    try wp_auto
    iapply HΦ; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial

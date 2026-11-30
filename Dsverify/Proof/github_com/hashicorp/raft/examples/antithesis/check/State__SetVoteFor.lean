/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.SetVoteFor`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SetVoteFor
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__MayVote
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setStr
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.RaftActLaws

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

theorem State.SetVoteFor.wp_proof
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_MayVote : State.MayVote.spec (GF := GF) (hG := hG))
    (wp_setStr : setStr.spec (GF := GF) (hG := hG)) :
    State.SetVoteFor.spec (GF := GF) (hG := hG) := by
  intro p s k c o
  wp_start as ⟨#Hs, %Hk⟩
  obtain ⟨hk0, hkn, Ho⟩ := Hk
  subst Ho
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  have hkN : sint.nat k < s.cfg.server.length := by word
  have hk' : ¬ sint.Z k < 0 := by omega
  have hk : ((sint.nat k : Nat) : Int) = sint.Z k := by word
  icases intsRO_at g.VoteTerm' s.voteTerm k (by rw [HWf.len_voteTerm]; exact ⟨hk0, hkn⟩) $$ HVoteTerm with ⟨%w1, #Hw1, %Hw1v⟩
  icases intsRO_at g.CurrentTerm' s.currentTerm k (by rw [HWf.len_currentTerm]; exact ⟨hk0, hkn⟩) $$ HCurrentTerm with ⟨%w2, #Hw2, %Hw2v⟩
  try wp_auto
  wp_apply wp_load_at g.VoteTerm' k w1 hk0 $$ [Hw1]
  · iexact Hw1
  try iintro -
  try wp_auto
  wp_apply wp_load_at g.CurrentTerm' k w2 hk0 $$ [Hw2]
  · iexact Hw2
  try iintro -
  try wp_auto
  wp_if_destruct
  · have heq : s.voteTerm[sint.nat k]! = s.currentTerm[sint.nat k]! := by rw [← Hw1v, ← Hw2v, Hif]
    try wp_auto
    iapply HΦ
    unfold State.setVoteFor
    simp only [heq, beq_self_eq_true, ↓reduceIte]
    simp only [succOwn]; ipureintro; trivial
  · have hne : (s.voteTerm[sint.nat k]! == s.currentTerm[sint.nat k]!) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply Hif; rw [sint_eq_iff, Hw1v, Hw2v]; exact h
    try wp_auto
    wp_apply wp_MayVote p s k c $$ [Hs]
    · iframe Hs; ipureintro; exact ⟨hk0, hkn⟩
    cases hm : s.mayVote (sint.nat k) c
    · try wp_auto
      iapply HΦ
      unfold State.setVoteFor
      simp only [hne, hm, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      simp only [succOwn]; ipureintro; trivial
    · try wp_auto
      wp_apply wp_clone p s $$ [Hs] as %q Hq
      · iexact Hs
      try wp_auto
      wp_apply wp_setStr g.VoteFor' s.voteFor k c $$ [HVoteFor] as %u #Hu
      · iframe HVoteFor; ipureintro; rw [HWf.len_voteFor]; exact hkn
      try wp_auto
      wp_apply wp_set_voteFor q s u (setStr s.voteFor (sint.Z k) c) (by unfold setStr; rw [setAt_length, HWf.len_voteFor]) $$ [Hq Hu] as Hq
      · iframe Hq Hu
      try wp_auto
      iapply HΦ
      unfold State.setVoteFor
      simp only [hne, hm, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      rw [hk]
      simp only [succOwn]
      iframe Hq

end proof

end HraftCheck
end EtcdGrove
end Perennial

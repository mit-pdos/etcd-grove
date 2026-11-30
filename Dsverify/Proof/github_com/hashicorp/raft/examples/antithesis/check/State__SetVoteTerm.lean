/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.SetVoteTerm`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SetVoteTerm
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__MayVote
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setInt
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__name
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.votesAdd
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

theorem State.SetVoteTerm.wp_proof
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_MayVote : State.MayVote.spec (GF := GF) (hG := hG))
    (wp_setInt : setInt.spec (GF := GF) (hG := hG))
    (wp_name : State.name.spec (GF := GF) (hG := hG))
    (wp_votesAdd : votesAdd.spec (GF := GF) (hG := hG)) :
    State.SetVoteTerm.spec (GF := GF) (hG := hG) := by
  intro p s k o
  wp_start as ⟨#Hs, %Hk⟩
  obtain ⟨hk0, hkn, hB, Ho⟩ := Hk
  subst Ho
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  have hkN : sint.nat k < s.cfg.server.length := by word
  have hk' : ¬ sint.Z k < 0 := by omega
  have hk : ((sint.nat k : Nat) : Int) = sint.Z k := by word
  ihave #HCfg0 := HCfg
  iunfold configRO at HCfg0
  icases HCfg0 with ⟨%gc, #Hc, #Hsrv, %Hcf⟩
  iStructNamed Hc
  icases intsRO_at g.VoteTerm' s.voteTerm k (by rw [HWf.len_voteTerm]; exact ⟨hk0, hkn⟩) $$ HVoteTerm with ⟨%w1, #Hw1, %Hw1v⟩
  icases intsRO_at g.CurrentTerm' s.currentTerm k (by rw [HWf.len_currentTerm]; exact ⟨hk0, hkn⟩) $$ HCurrentTerm with ⟨%w2, #Hw2, %Hw2v⟩
  ihave #Hvf := strsRO_at g.VoteFor' s.voteFor k (by rw [HWf.len_voteFor]; exact ⟨hk0, hkn⟩) $$ HVoteFor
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
    unfold State.setVoteTerm
    simp only [heq, beq_self_eq_true, ↓reduceIte]
    simp only [succOwn]; ipureintro; trivial
  · have hne : (s.voteTerm[sint.nat k]! == s.currentTerm[sint.nat k]!) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply Hif; rw [sint_eq_iff, Hw1v, Hw2v]; exact h
    try wp_auto
    wp_apply wp_load_at g.VoteFor' k _ hk0 $$ [Hvf]
    · iexact Hvf
    try iintro -
    try wp_auto
    wp_if_destruct
    · have hnil : (s.voteFor[sint.nat k]! == s.cfg.nil) = true := by rw [← Hcf.1]; simpa using Hif
      try wp_auto
      iapply HΦ
      unfold State.setVoteTerm
      simp only [hne, hnil, Bool.false_eq_true, ↓reduceIte]
      simp only [succOwn]; ipureintro; trivial
    · have hnil : (s.voteFor[sint.nat k]! == s.cfg.nil) = false := by rw [← Hcf.1]; simpa using Hif
      try wp_auto
      wp_apply wp_load_at g.VoteFor' k _ hk0 $$ [Hvf]
      · iexact Hvf
      try iintro -
      try wp_auto
      wp_apply wp_MayVote p s k _ $$ [Hs]
      · iframe Hs; ipureintro; exact ⟨hk0, hkn⟩
      cases hm : s.mayVote (sint.nat k) (s.voteFor[sint.nat k]!)
      · try wp_auto
        iapply HΦ
        unfold State.setVoteTerm
        simp only [hne, hnil, hm, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
        simp only [succOwn]; ipureintro; trivial
      · try wp_auto
        wp_apply wp_clone p s $$ [Hs] as %q Hq
        · iexact Hs
        try wp_auto
        wp_apply wp_load_at g.CurrentTerm' k w2 hk0 $$ [Hw2]
        · iexact Hw2
        try iintro -
        try wp_auto
        wp_apply wp_setInt g.VoteTerm' s.voteTerm k w2 $$ [HVoteTerm] as %u1 #Hu1
        · iframe HVoteTerm; ipureintro; rw [HWf.len_voteTerm]; exact hkn
        try wp_auto
        wp_apply wp_set_voteTerm q s u1 (setInt s.voteTerm (sint.Z k) (sint.Z w2)) (by unfold setInt; rw [setAt_length, HWf.len_voteTerm]) $$ [Hq Hu1] as Hq
        · iframe Hq Hu1
        try wp_auto
        wp_apply wp_name p s k $$ [Hs]
        · iframe Hs; ipureintro; exact ⟨hk0, hkn⟩
        try wp_auto
        wp_apply wp_load_at g.CurrentTerm' k w2 hk0 $$ [Hw2]
        · iexact Hw2
        try iintro -
        try wp_auto
        wp_apply wp_load_at g.VoteFor' k _ hk0 $$ [Hvf]
        · iexact Hvf
        try iintro -
        try wp_auto
        wp_apply wp_votesAdd g.Votes' s.votes _ ({ voter := s.name (sint.nat k), term := s.currentTerm[sint.nat k]!, cand := s.voteFor[sint.nat k]! } : VoteRec) $$ [HVotes] as %u2 #Hu2
        · iframe HVotes; ipureintro
          refine ⟨⟨rfl, Hw2v, rfl⟩, hB.votes_len⟩
        try wp_auto
        wp_apply wp_set_votes q ({ s with voteTerm := setInt s.voteTerm (sint.Z k) (sint.Z w2) }) u2 _ $$ [Hq Hu2] as Hq
        · iframe Hq Hu2
        try wp_auto
        iapply HΦ
        unfold State.setVoteTerm
        simp only [hne, hnil, hm, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
        rw [hk, ← Hw2v]
        simp only [succOwn]
        iframe Hq

end proof

end HraftCheck
end EtcdGrove
end Perennial

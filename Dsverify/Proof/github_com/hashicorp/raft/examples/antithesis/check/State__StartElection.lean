/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.StartElection`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__StartElection
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__MayStartElection
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setInt
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__VoteRequest
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsAdd
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setBool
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

theorem State.StartElection.wp_proof
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_MayStartElection : State.MayStartElection.spec (GF := GF) (hG := hG))
    (wp_setInt : setInt.spec (GF := GF) (hG := hG))
    (wp_VoteRequest : State.VoteRequest.spec (GF := GF) (hG := hG))
    (wp_factsAdd : factsAdd.spec (GF := GF) (hG := hG))
    (wp_setBool : setBool.spec (GF := GF) (hG := hG)) :
    State.StartElection.spec (GF := GF) (hG := hG) := by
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
  have hct := hB.ct HWf hkN
  ihave #Hr := strsRO_at g.Role' s.role k (by rw [HWf.len_role]; exact ⟨hk0, hkn⟩) $$ HRole
  icases intsRO_at g.CurrentTerm' s.currentTerm k (by rw [HWf.len_currentTerm]; exact ⟨hk0, hkn⟩) $$ HCurrentTerm with ⟨%w, #Hw, %Hwv⟩
  have hw1 : sint.Z (w + W64 1) = s.currentTerm[sint.nat k]! + 1 := by
    rw [sint_add_one (by omega), Hwv]
  try wp_auto
  wp_apply wp_load_at g.Role' k _ hk0 $$ [Hr]
  · iexact Hr
  try iintro -
  try wp_auto
  wp_if_destruct
  · have hrole := Hif
    wp_apply wp_MayStartElection p s k $$ [Hs]
    · iframe Hs; ipureintro; exact ⟨hk0, hkn, hB.cfg, hct⟩
    cases hm : s.mayStartElection (sint.nat k)
    · try wp_auto
      iapply HΦ
      unfold State.startElection
      rw [show (s.role[sint.nat k]! != candidate) = false by unfold candidate; simpa using hrole]
      simp only [Bool.false_eq_true, ↓reduceIte, hm, Bool.not_false]
      simp only [succOwn]; ipureintro; trivial
    · try wp_auto
      wp_apply wp_clone p s $$ [Hs] as %q Hq
      · iexact Hs
      try wp_auto
      wp_apply wp_load_at g.CurrentTerm' k w hk0 $$ [Hw]
      · iexact Hw
      try iintro -
      try wp_auto
      wp_apply wp_setInt g.CurrentTerm' s.currentTerm k (w + W64 1) $$ [HCurrentTerm] as %u1 #Hu1
      · iframe HCurrentTerm; ipureintro; rw [HWf.len_currentTerm]; exact hkn
      try wp_auto
      wp_apply wp_set_currentTerm q s u1 (setInt s.currentTerm (sint.Z k) (sint.Z (w + W64 1))) (by unfold setInt; rw [setAt_length, HWf.len_currentTerm]) $$ [Hq Hu1] as Hq
      · iframe Hq Hu1
      try wp_auto
      wp_apply wp_load_at g.CurrentTerm' k w hk0 $$ [Hw]
      · iexact Hw
      try iintro -
      try wp_auto
      wp_apply wp_VoteRequest p s k (w + W64 1) $$ [Hs] as %gf #Hgf
      · iframe Hs; ipureintro; exact ⟨hk0, hkn⟩
      try wp_auto
      wp_apply wp_factsAdd g.Msgs' s.msgs gf _ $$ [HMsgs Hgf] as %u2 #Hu2
      · iframe HMsgs Hgf; ipureintro; exact hB.msgs_len
      try wp_auto
      wp_apply wp_set_msgs q ({ s with currentTerm := setInt s.currentTerm (sint.Z k) (sint.Z (w + W64 1)) }) u2 _ $$ [Hq Hu2] as Hq
      · iframe Hq Hu2
      try wp_auto
      wp_apply wp_setBool g.Transfer' s.transfer k false $$ [HTransfer] as %u3 #Hu3
      · iframe HTransfer; ipureintro; rw [HWf.len_transfer]; exact hkn
      try wp_auto
      wp_apply wp_set_transfer q ({ s with currentTerm := setInt s.currentTerm (sint.Z k) (sint.Z (w + W64 1)), msgs := factsAdd s.msgs (s.voteRequest (sint.nat k) (sint.Z (w + W64 1))) }) u3 (setBool s.transfer (sint.Z k) false) (by unfold setBool; rw [setAt_length, HWf.len_transfer]) $$ [Hq Hu3] as Hq
      · iframe Hq Hu3
      try wp_auto
      iapply HΦ
      unfold State.startElection
      rw [show (s.role[sint.nat k]! != candidate) = false by unfold candidate; simpa using hrole]
      simp only [Bool.false_eq_true, ↓reduceIte, hm, Bool.not_true]
      rw [← hw1, hk]
      simp only [succOwn]
      iframe Hq
  · have hrole := Hif
    try wp_auto
    iapply HΦ
    unfold State.startElection
    rw [show (s.role[sint.nat k]! != candidate) = true by unfold candidate; simpa using hrole]
    simp only [↓reduceIte]
    simp only [succOwn]; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial

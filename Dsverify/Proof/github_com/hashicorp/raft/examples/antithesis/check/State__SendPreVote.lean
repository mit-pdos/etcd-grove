/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.SendPreVote`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SendPreVote
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__PreVoteRequest
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsAdd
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

theorem State.SendPreVote.wp_proof
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_PreVoteRequest : State.PreVoteRequest.spec (GF := GF) (hG := hG))
    (wp_factsAdd : factsAdd.spec (GF := GF) (hG := hG)) :
    State.SendPreVote.spec (GF := GF) (hG := hG) := by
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
  ihave #HCfg0 := HCfg
  iunfold configRO at HCfg0
  icases HCfg0 with ⟨%gc, #Hc, #Hsrv, %Hcf⟩
  iStructNamed Hc
  wp_auto
  cases hpv : gc.PreVote'
  · -- `!s.Cfg.PreVote`
    wp_auto
    iapply HΦ
    unfold State.sendPreVote
    rw [show s.cfg.preVote = false by rw [← Hcf.2.1, hpv]]
    simp only [Bool.not_false, ↓reduceIte]
    simp only [succOwn]; ipureintro; trivial
  · have hpvl : s.cfg.preVote = true := by rw [← Hcf.2.1, hpv]
    wp_auto
    ihave #Hr := strsRO_at g.Role' s.role k (by rw [HWf.len_role]; exact ⟨hk0, hkn⟩) $$ HRole
    wp_apply wp_load_at g.Role' k _ hk0 $$ [Hr]
    · iexact Hr
    iintro -
    wp_auto
    wp_if_destruct
    · have hrole := Hif
      ihave #Hct := intsRO_at g.CurrentTerm' s.currentTerm k (by rw [HWf.len_currentTerm]; exact ⟨hk0, hkn⟩) $$ HCurrentTerm
      icases Hct with ⟨%w, #Hw, %Hwv⟩
      wp_apply wp_clone p s $$ [Hs] as %q Hq
      · iexact Hs
      try wp_auto
      wp_apply wp_load_at g.CurrentTerm' k w hk0 $$ [Hw]
      · iexact Hw
      try wp_auto
      have hct := hB.ct HWf hkN
      have hw1 : sint.Z (w + W64 1) = s.currentTerm[sint.nat k]! + 1 := by
        rw [sint_add_one (by omega), Hwv]
      wp_apply wp_PreVoteRequest p s k (w + W64 1) $$ [Hs] as %gf #Hgf
      · iframe Hs; ipureintro; exact ⟨hk0, hkn⟩
      try wp_auto
      wp_apply wp_factsAdd g.Msgs' s.msgs gf _ $$ [HMsgs Hgf] as %u #Hu
      · iframe HMsgs Hgf; ipureintro; exact hB.msgs_len
      try wp_auto
      wp_apply wp_set_msgs q s u _ $$ [Hq Hu] as Hq
      · iframe Hq Hu
      try wp_auto
      iapply HΦ
      unfold State.sendPreVote
      rw [hpvl, ← hw1]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [show (s.role[sint.nat k]! != candidate) = false by
        unfold candidate; simpa using hrole]
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [succOwn]
      iframe Hq
    · have hrole := Hif
      try wp_auto
      iapply HΦ
      unfold State.sendPreVote
      rw [hpvl]
      rw [show (s.role[sint.nat k]! != candidate) = true by
        unfold candidate; simpa using hrole]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [succOwn]; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial

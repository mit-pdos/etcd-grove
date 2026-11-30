/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.LedCommit`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LedCommit
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.At
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__name
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.leadersHas
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Acked
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__IsQuorum
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws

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

set_option goose.wp.extras false in
theorem State.LedCommit.wp_proof
    (wp_at : At.spec (GF := GF) (hG := hG))
    (wp_name : State.name.spec (GF := GF) (hG := hG))
    (wp_lh : leadersHas.spec (GF := GF) (hG := hG))
    (wp_ack : State.Acked.spec (GF := GF) (hG := hG))
    (wp_q : State.IsQuorum.spec (GF := GF) (hG := hG)) :
    State.LedCommit.spec (GF := GF) (hG := hG) := by
  intro p s k c b
  wp_start as ⟨#Hs, %Hpre⟩
  obtain ⟨Hk0, Hk1, Hcb, Hb⟩ := Hpre
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.ledCommit at Hb
  have hkl : 0 ≤ sint.Z k ∧ sint.Z k < s.log.length := by rw [HWf.len_log]; exact ⟨Hk0, Hk1⟩
  icases logsRO_at _ _ k hkl $$ HLog with ⟨%lv, #Hlv, #Hl⟩
  ihave %Hlen := logRO_len lv _ $$ Hl
  wpx
  wp_apply wp_load_at g.Log' k lv Hk0 $$ [Hlv]
  · iexact Hlv
  wpx
  wp_if_destruct
  · rw [if_neg (by simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not]; omega)] at Hb
    obtain ⟨x, hx, Hb⟩ := bind_ok Hb
    wpx
    wp_apply wp_load_at g.Log' k lv Hk0 $$ [Hlv]
    · iexact Hlv
    wpx
    wp_apply wp_at lv _ c x $$ [Hl] as %ge %Hge
    · iframe Hl; ipureintro; exact hx
    wpx
    wp_apply wp_name p s k $$ [Hs]
    · iframe Hs; ipureintro; exact ⟨Hk0, Hk1⟩
    wpx
    have hlr : leaderRel { Server' := s.name (sint.nat k), Term' := ge.Term' } { server := s.name (sint.nat k), term := x.term } :=
      ⟨rfl, Hge.1⟩
    wp_apply wp_lh g.Leaders' s.leaders _ _ $$ [HLeaders]
    · iframe HLeaders; ipureintro; exact hlr
    wpx
    dsimp only at Hb
    cases hlh : leadersHas s.leaders { server := s.name (sint.nat k), term := x.term }
    · rw [hlh] at Hb
      simp only [Bool.not_false, if_true] at Hb
      cases Hb
      wpx
      iapply HΦ; iempintro
    · rw [hlh] at Hb
      simp only [Bool.not_true, Bool.false_eq_true, if_false] at Hb
      obtain ⟨x2, hx2, Hb⟩ := bind_ok Hb
      rw [hx] at hx2; cases hx2
      cases Hb
      wpx
      wp_apply wp_load_at g.Log' k lv Hk0 $$ [Hlv]
      · iexact Hlv
      wpx
      wp_apply wp_at lv _ c x $$ [Hl] as %ge2 %Hge2
      · iframe Hl; ipureintro; exact hx
      wpx
      wp_apply wp_ack p s k ge2.Term' c $$ [Hs] as %u #Hu
      · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, Hcb⟩
      wpx
      have hal := State.acked_length s (sint.nat k) (sint.Z ge2.Term') (sint.Z c)
      have hcb : (s.cfg.server.length : Int) < 2 ^ 61 := Hcb
      wp_apply wp_q p s u _ $$ [Hs Hu]
      · iframe Hs Hu; ipureintro; omega
      wpx
      rw [Hge2.1]
      iapply HΦ; iempintro
  · rw [if_pos (by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega)] at Hb
    cases Hb
    wpx
    iapply HΦ; iempintro

end proof

end HraftCheck
end EtcdGrove
end Perennial

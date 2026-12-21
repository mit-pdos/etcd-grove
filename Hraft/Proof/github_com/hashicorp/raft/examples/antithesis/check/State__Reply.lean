/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.Reply`.
-/
module

public import Proof.AbstractBullets
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Reply
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Set__Has
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__kind
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__resp
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Resp__granted
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__req
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__term
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__src
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.votesHas
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsAdd
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__commitMove
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Resp__term
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.PreVoteFact
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__UpToDate
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsHas
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.PreGrantFact
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__TimeoutNow
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Resp__success
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.AppendFact
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__PrevOk
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__HasFirst
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.AckFact
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__confirmAck
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__moved
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__commit
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.setInt
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LateCommit
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Installable
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__index
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.check.Within.OkP

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -17% of this module's CPU (2026-12-21; notes/STATUS.md, "Build performance (2026-12-21)").
set_option abstractBullets 20

-- Build speed: the unused-variables linter cost 0.8s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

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

set_option maxHeartbeats 1600000 in
set_option goose.wp.extras false in
theorem State.Reply.wp_proof
    (wp_has : Set.Has.spec (GF := GF) (hG := hG))
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_idx : State.idx.spec (GF := GF) (hG := hG))
    (wp_kind : Event.kind.spec (GF := GF) (hG := hG))
    (wp_resp : Event.resp.spec (GF := GF) (hG := hG))
    (wp_gr : Resp.granted.spec (GF := GF) (hG := hG))
    (wp_req : Event.req.spec (GF := GF) (hG := hG))
    (wp_rt : Req.term.spec (GF := GF) (hG := hG))
    (wp_src : Event.src.spec (GF := GF) (hG := hG))
    (wp_vh : votesHas.spec (GF := GF) (hG := hG))
    (wp_fa : factsAdd.spec (GF := GF) (hG := hG))
    (wp_cm : State.commitMove.spec (GF := GF) (hG := hG))
    (wp_rst : Resp.term.spec (GF := GF) (hG := hG))
    (wp_pvf : PreVoteFact.spec (GF := GF) (hG := hG))
    (wp_utd : State.UpToDate.spec (GF := GF) (hG := hG))
    (wp_fh : factsHas.spec (GF := GF) (hG := hG))
    (wp_pgf : PreGrantFact.spec (GF := GF) (hG := hG))
    (wp_tn : State.TimeoutNow.spec (GF := GF) (hG := hG))
    (wp_succ : Resp.success.spec (GF := GF) (hG := hG))
    (wp_af : AppendFact.spec (GF := GF) (hG := hG))
    (wp_po : State.PrevOk.spec (GF := GF) (hG := hG))
    (wp_hf : State.HasFirst.spec (GF := GF) (hG := hG))
    (wp_ack : AckFact.spec (GF := GF) (hG := hG))
    (wp_ca : State.confirmAck.spec (GF := GF) (hG := hG))
    (wp_mv : State.moved.spec (GF := GF) (hG := hG))
    (wp_cmt : Event.commit.spec (GF := GF) (hG := hG))
    (wp_si : setInt.spec (GF := GF) (hG := hG))
    (wp_lc : State.LateCommit.spec (GF := GF) (hG := hG))
    (wp_inst : Installable.spec (GF := GF) (hG := hG))
    (wp_ri : Req.index.spec (GF := GF) (hG := hG)) :
    State.Reply.spec (GF := GF) (hG := hG) := by
  intro p s n e ev o
  wp_start as ⟨#Hs, #He, %Hpre⟩
  obtain ⟨Hbf, Ho⟩ := Hpre
  have Hbd := Hbf.bounded
  obtain ⟨bb, hW, hnums, hroom⟩ := Hbf
  have hcb : Config.Bounded s.cfg := hW.cfg
  have hN := numBound_eq
  have hbb : (bb : Int) < numBound := by have := hroom; omega
  have hml : (s.msgs.length : Int) + 1 < 2 ^ 63 := by have := hW.msgs_len; omega
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.reply at Ho
  wpx
  wp_method_call
  try wp_auto
  wp_apply wp_has g.Ready' s.ready n $$ [HReady]
  · iexact HReady
  wpx
  cases hr : s.ready.has n
  · rw [hr] at Ho; simp only [Bool.not_false, if_true] at Ho; cases Ho
    wpx
    wp_apply wp_clone p s $$ [Hs] as %q Hq
    · iexact Hs
    wpx
    iapply HΦ; iunfold succOwn; isplitr
    · ipureintro; rfl
    iexact Hq
  rw [hr] at Ho; simp only [Bool.not_true, Bool.false_eq_true, if_false] at Ho
  obtain ⟨k, hk, Ho⟩ := bind_ok (m := s.idx n) Ho
  obtain ⟨kd, hkd, Ho⟩ := bind_ok (m := ev.kind_) Ho
  wpx
  wp_apply wp_idx p s n k $$ [Hs] as %wk %Hwk
  · iframe Hs; ipureintro; exact hk
  obtain ⟨Hwk1, Hwk2⟩ := Hwk
  have Hk0 : 0 ≤ sint.Z wk := by omega
  have hkn : sint.nat wk = k := by have := sint_nat_cast Hk0; omega
  have Hk1 : sint.Z wk < s.cfg.server.length := by rw [Hwk1]; exact_mod_cast Hwk2
  subst hkn
  have hkN : sint.nat wk < s.cfg.server.length := Hwk2
  have hk' : ((sint.nat wk : Nat) : Int) = sint.Z wk := sint_nat_cast Hk0
  have hkr : 0 ≤ sint.Z wk ∧ sint.Z wk < s.cfg.server.length := ⟨Hk0, Hk1⟩
  icases intsRO_at _ _ wk (by rw [HWf.len_currentTerm]; exact hkr) $$ HCurrentTerm with ⟨%wct, #Hct, %Hctv⟩
  wpx
  wp_apply wp_kind e ev kd $$ [He]
  · iframe He; ipureintro; exact hkd
  wpx
  wp_if_destruct
  · -- vote
    simp only [beq_self_eq_true, if_true] at Ho
    obtain ⟨rs, hrs, Ho⟩ := bind_ok (m := ev.resp_) Ho
    obtain ⟨gr, hgr, Ho⟩ := bind_ok (m := rs.granted_) Ho
    wpx
    wp_apply wp_resp e ev rs $$ [He] as %rp #Hrp
    · iframe He; ipureintro; exact hrs
    wpx
    wp_apply wp_gr rp rs gr $$ [Hrp]
    · iframe Hrp; ipureintro; exact hgr
    wpx
    cases gr
    · simp only [Bool.false_eq_true, if_false] at Ho
      obtain ⟨rs2, hrs2, Ho⟩ := bind_ok (m := ev.resp_) Ho
      rw [hrs] at hrs2; cases hrs2
      obtain ⟨t, ht, Ho⟩ := bind_ok (m := rs.term_) Ho
      wpx
      wp_apply wp_resp e ev rs $$ [He] as %rp2 #Hrp2
      · iframe He; ipureintro; exact hrs
      wpx
      wp_apply wp_rst rp2 rs t $$ [Hrp2] as %wt %Hwt
      · iframe Hrp2; ipureintro; exact ht
      wpx
      wp_apply wp_load_at g.CurrentTerm' wk wct Hk0 $$ [Hct]
      · iexact Hct
      wpx
      by_cases h1 : t ≤ s.currentTerm[sint.nat wk]!
      · rw [decide_eq_true (show sint.Z wt ≤ sint.Z wct by rw [Hwt, Hctv]; exact h1)]
        rw [if_neg (by simpa using h1)] at Ho
        wpx
        wp_apply wp_clone p s $$ [Hs] as %q Hq
        · iexact Hs
        wpx
        wp_apply wp_cm p s q s wk e ev o $$ [Hs Hq He] as %q2 %ok Hq2
        · iframe Hs Hq He; ipureintro; exact ⟨Hk0, Hk1, rfl, hcb, Ho⟩
        wpx
        iapply HΦ; iexact Hq2
      · rw [decide_eq_false (show ¬ sint.Z wt ≤ sint.Z wct by rw [Hwt, Hctv]; exact h1)]
        rw [if_pos (by simpa using h1)] at Ho; cases Ho
        wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
    · simp only [if_true] at Ho
      obtain ⟨rq, hrq, Ho⟩ := bind_ok (m := ev.req_) Ho
      obtain ⟨t, ht, Ho⟩ := bind_ok (m := rq.term_) Ho
      obtain ⟨sr, hsr, Ho⟩ := bind_ok (m := ev.src_) Ho
      wpx
      wp_apply wp_req e ev rq $$ [He] as %rp2 #Hrp2
      · iframe He; ipureintro; exact hrq
      wpx
      wp_apply wp_rt rp2 rq t $$ [Hrp2] as %wt %Hwt
      · iframe Hrp2; ipureintro; exact ht
      wpx
      wp_apply wp_src e ev sr $$ [He]
      · iframe He; ipureintro; exact hsr
      wpx
      wp_apply wp_vh g.Votes' s.votes _ { voter := n, term := t, cand := sr } $$ [HVotes]
      · iframe HVotes; ipureintro; exact ⟨rfl, Hwt, rfl⟩
      wpx
      cases hv : votesHas s.votes { voter := n, term := t, cand := sr }
      · simp only [hv, Bool.not_false, if_true] at Ho; cases Ho
        wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
      simp only [hv, Bool.not_true, Bool.false_eq_true, if_false] at Ho
      obtain ⟨sr2, hsr2, Ho⟩ := bind_ok (m := ev.src_) Ho
      rw [hsr] at hsr2; cases hsr2
      obtain ⟨rq2, hrq2, Ho⟩ := bind_ok (m := ev.req_) Ho
      rw [hrq] at hrq2; cases hrq2
      obtain ⟨t2, ht2, Ho⟩ := bind_ok (m := rq.term_) Ho
      rw [ht] at ht2; cases ht2
      wpx
      wp_apply wp_clone p s $$ [Hs] as %q Hq
      · iexact Hs
      wpx
      wp_apply wp_src e ev sr $$ [He]
      · iframe He; ipureintro; exact hsr
      wpx
      wp_apply wp_req e ev rq $$ [He] as %rp3 #Hrp3
      · iframe He; ipureintro; exact hrq
      wpx
      wp_apply wp_rt rp3 rq t $$ [Hrp3] as %wt3 %Hwt3
      · iframe Hrp3; ipureintro; exact ht
      wpx
      wp_apply wp_fa g.Msgs' s.msgs _ { type := go!"grant", src := n, dst := sr, term := t } $$ [HMsgs] as %ml #Hml
      · iframe HMsgs
        isplitl
        · iunfold factRO
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, Hwt3, rfl, rfl, rfl, rfl, rfl, rfl⟩
          iapply logRO_nil
        ipureintro; exact hml
      wpx
      wp_apply wp_set_msgs q s ml _ $$ [Hq Hml] as Hq
      · iframe Hq Hml
      wpx
      wp_apply wp_cm p s q _ wk e ev o $$ [Hs Hq He] as %q2 %ok Hq2
      · iframe Hs Hq He; ipureintro; exact ⟨Hk0, Hk1, rfl, hcb, Ho⟩
      wpx
      iapply HΦ; iexact Hq2
  rw [if_neg (by simpa using Hif)] at Ho
  wpx
  wp_if_destruct
  · -- prevote
    simp only [beq_self_eq_true, if_true] at Ho
    obtain ⟨rs, hrs, Ho⟩ := bind_ok (m := ev.resp_) Ho
    obtain ⟨gr, hgr, Ho⟩ := bind_ok (m := rs.granted_) Ho
    wpx
    wp_apply wp_clone p s $$ [Hs] as %q Hq
    · iexact Hs
    wpx
    wp_apply wp_resp e ev rs $$ [He] as %rp #Hrp
    · iframe He; ipureintro; exact hrs
    wpx
    wp_apply wp_gr rp rs gr $$ [Hrp]
    · iframe Hrp; ipureintro; exact hgr
    wpx
    cases gr
    · simp only [Bool.false_eq_true, if_false] at Ho
      wpx
      wp_apply wp_cm p s q s wk e ev o $$ [Hs Hq He] as %q2 %ok Hq2
      · iframe Hs Hq He; ipureintro; exact ⟨Hk0, Hk1, rfl, hcb, Ho⟩
      wpx
      iapply HΦ; iexact Hq2
    simp only [if_true] at Ho
    obtain ⟨sr, hsr, Ho⟩ := bind_ok (m := ev.src_) Ho
    wpx
    wp_apply wp_src e ev sr $$ [He]
    · iframe He; ipureintro; exact hsr
    wpx
    wp_if_destruct
    · simp only [Hif, bne_self_eq_false, Bool.not_false, if_true] at Ho; cases Ho
      wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
    rw [if_neg (by simpa using Hif)] at Ho
    obtain ⟨sr2, hsr2, Ho⟩ := bind_ok (m := ev.src_) Ho
    rw [hsr] at hsr2; cases hsr2
    obtain ⟨rq, hrq, Ho⟩ := bind_ok (m := ev.req_) Ho
    obtain ⟨f, hf, Ho⟩ := bind_ok (m := preVoteFact sr rq) Ho
    wpx
    wp_apply wp_src e ev sr $$ [He]
    · iframe He; ipureintro; exact hsr
    wpx
    wp_apply wp_req e ev rq $$ [He] as %rp2 #Hrp2
    · iframe He; ipureintro; exact hrq
    wpx
    wp_apply wp_pvf sr rp2 rq f $$ [Hrp2] as %gf #Hgf
    · iframe Hrp2; ipureintro; exact hf
    ihave #Hgfc := Hgf
    iunfold factRO at Hgfc
    icases Hgfc with ⟨%Hgfr, #-⟩
    wpx
    wp_apply wp_load_at g.CurrentTerm' wk wct Hk0 $$ [Hct]
    · iexact Hct
    wpx
    by_cases h1 : f.term ≥ s.currentTerm[sint.nat wk]!
    · rw [decide_eq_true (show sint.Z wct ≤ sint.Z gf.Term' by rw [Hctv, Hgfr.2.2.2.1]; exact h1)]
      rw [if_neg (by simpa using h1)] at Ho
      wpx
      wp_apply wp_utd p s gf f wk $$ [Hs Hgf]
      · iframe Hs Hgf; ipureintro; exact hkr
      wpx
      cases hu : s.upToDate f (sint.nat wk)
      · simp only [hu, Bool.not_false, if_true] at Ho; cases Ho
        wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
      simp only [hu, Bool.not_true, Bool.false_eq_true, if_false] at Ho
      wpx
      wp_apply wp_fh g.Msgs' s.msgs gf f $$ [HMsgs Hgf]
      · iframe HMsgs Hgf
      wpx
      cases hfh : factsHas s.msgs f
      · simp only [hfh, Bool.false_eq_true, if_false] at Ho
        wpx
        wp_apply wp_cm p s q s wk e ev o $$ [Hs Hq He] as %q2 %ok Hq2
        · iframe Hs Hq He; ipureintro; exact ⟨Hk0, Hk1, rfl, hcb, Ho⟩
        wpx
        iapply HΦ; iexact Hq2
      simp only [hfh, if_true] at Ho
      obtain ⟨sr3, hsr3, Ho⟩ := bind_ok (m := ev.src_) Ho
      rw [hsr] at hsr3; cases hsr3
      obtain ⟨rq3, hrq3, Ho⟩ := bind_ok (m := ev.req_) Ho
      rw [hrq] at hrq3; cases hrq3
      obtain ⟨pg, hpg, Ho⟩ := bind_ok (m := preGrantFact n sr rq) Ho
      wpx
      wp_apply wp_src e ev sr $$ [He]
      · iframe He; ipureintro; exact hsr
      wpx
      wp_apply wp_req e ev rq $$ [He] as %rp3 #Hrp3
      · iframe He; ipureintro; exact hrq
      wpx
      wp_apply wp_pgf n sr rp3 rq pg $$ [Hrp3] as %gpg #Hgpg
      · iframe Hrp3; ipureintro; exact hpg
      wpx
      wp_apply wp_fa g.Msgs' s.msgs gpg pg $$ [HMsgs Hgpg] as %ml #Hml
      · iframe HMsgs Hgpg; ipureintro; exact hml
      wpx
      wp_apply wp_set_msgs q s ml _ $$ [Hq Hml] as Hq
      · iframe Hq Hml
      wpx
      wp_apply wp_cm p s q _ wk e ev o $$ [Hs Hq He] as %q2 %ok Hq2
      · iframe Hs Hq He; ipureintro; exact ⟨Hk0, Hk1, rfl, hcb, Ho⟩
      wpx
      iapply HΦ; iexact Hq2
    · rw [decide_eq_false (show ¬ sint.Z wct ≤ sint.Z gf.Term' by rw [Hctv, Hgfr.2.2.2.1]; exact h1)]
      rw [if_pos (by simpa using h1)] at Ho; cases Ho
      wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
  rw [if_neg (by simpa using Hif)] at Ho
  wpx
  wp_if_destruct
  · -- timeoutnow
    simp only [beq_self_eq_true, if_true] at Ho
    wpx
    wp_method_call
    try wp_auto
    wp_apply wp_has g.Tn' s.tn n $$ [HTn]
    · iexact HTn
    wpx
    cases ht : s.tn.has n
    · simp only [ht, Bool.false_eq_true, if_false] at Ho; cases Ho
      wpx
      wp_apply wp_clone p s $$ [Hs] as %q Hq
      · iexact Hs
      wpx
      iapply HΦ; iunfold succOwn; isplitr
      · ipureintro; rfl
      iexact Hq
    · simp only [ht, if_true] at Ho; cases Ho
      wpx
      wp_apply wp_tn p s wk $$ [Hs] as %q %ok Hq
      · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, Hbd⟩
      wpx
      iapply HΦ; iexact Hq
  rw [if_neg (by simpa using Hif)] at Ho
  wpx
  wp_if_destruct
  · -- append
    simp only [beq_self_eq_true, if_true] at Ho
    obtain ⟨rs, hrs, Ho⟩ := bind_ok (m := ev.resp_) Ho
    obtain ⟨sc, hsc, Ho⟩ := bind_ok (m := rs.success_) Ho
    wpx
    wp_apply wp_resp e ev rs $$ [He] as %rp #Hrp
    · iframe He; ipureintro; exact hrs
    wpx
    wp_apply wp_succ rp rs sc $$ [Hrp]
    · iframe Hrp; ipureintro; exact hsc
    wpx
    cases sc
    · simp only [Bool.false_eq_true, if_false] at Ho
      obtain ⟨rs2, hrs2, Ho⟩ := bind_ok (m := ev.resp_) Ho
      rw [hrs] at hrs2; cases hrs2
      obtain ⟨t, ht, Ho⟩ := bind_ok (m := rs.term_) Ho
      wpx
      wp_apply wp_resp e ev rs $$ [He] as %rp2 #Hrp2
      · iframe He; ipureintro; exact hrs
      wpx
      wp_apply wp_rst rp2 rs t $$ [Hrp2] as %wt %Hwt
      · iframe Hrp2; ipureintro; exact ht
      wpx
      wp_apply wp_load_at g.CurrentTerm' wk wct Hk0 $$ [Hct]
      · iexact Hct
      wpx
      by_cases h1 : t ≤ s.currentTerm[sint.nat wk]!
      · rw [decide_eq_true (show sint.Z wt ≤ sint.Z wct by rw [Hwt, Hctv]; exact h1)]
        rw [if_neg (by simpa using h1)] at Ho
        wpx
        wp_apply wp_clone p s $$ [Hs] as %q Hq
        · iexact Hs
        wpx
        wp_apply wp_cm p s q s wk e ev o $$ [Hs Hq He] as %q2 %ok Hq2
        · iframe Hs Hq He; ipureintro; exact ⟨Hk0, Hk1, rfl, hcb, Ho⟩
        wpx
        iapply HΦ; iexact Hq2
      · rw [decide_eq_false (show ¬ sint.Z wt ≤ sint.Z wct by rw [Hwt, Hctv]; exact h1)]
        rw [if_pos (by simpa using h1)] at Ho; cases Ho
        wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
    simp only [if_true] at Ho
    obtain ⟨sr, hsr, Ho⟩ := bind_ok (m := ev.src_) Ho
    obtain ⟨rq, hrq, Ho⟩ := bind_ok (m := ev.req_) Ho
    obtain ⟨m, hm, Ho⟩ := bind_ok (m := appendFact sr n rq) Ho
    have hrqe : rq = ev.req := WOps.Event.req__eq hrq
    have hmeq := WOps.appendFact_eq hm
    have hmp : m.prevLogIndex = rq.prevLogIndex := by rw [hmeq]
    have hmes : m.entries = rq.entries := by rw [hmeq]
    have hpl : numOk rq.prevLogIndex := by rw [hrqe]; exact hnums.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
    have hel : (rq.entries.length : Int) < numBound := by
      rw [hrqe]; have : ev.req.entries.length ≤ ev.weight := by unfold Event.weight Event.size; omega
      omega
    have hpl' := hpl
    unfold numOk at hpl'
    wpx
    wp_apply wp_src e ev sr $$ [He]
    · iframe He; ipureintro; exact hsr
    wpx
    wp_apply wp_req e ev rq $$ [He] as %rp2 #Hrp2
    · iframe He; ipureintro; exact hrq
    wpx
    wp_apply wp_af sr n rp2 rq m $$ [Hrp2] as %gm #Hgm
    · iframe Hrp2; ipureintro; exact hm
    ihave #Hgmc := Hgm
    iunfold factRO at Hgmc
    icases Hgmc with ⟨%Hmr, #Hme⟩
    ihave %Hml := logRO_len _ _ $$ Hme
    have hlast : sint.Z (gm.PrevLogIndex' + gm.Entries'.len) = m.prevLogIndex + m.entries.length := by
      rw [sint_add (by rw [Hmr.2.2.2.2.2.2.1, Hml, hmp, hmes]; omega) (by rw [Hmr.2.2.2.2.2.2.1, Hml, hmp, hmes]; omega),
        Hmr.2.2.2.2.2.2.1, Hml]
    wpx
    wp_apply wp_fh g.Msgs' s.msgs gm m $$ [HMsgs Hgm]
    · iframe HMsgs Hgm
    wpx
    cases h1 : factsHas s.msgs m
    · simp only [h1, Bool.not_false, if_true] at Ho; cases Ho
      wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
    simp only [h1, Bool.not_true, Bool.false_eq_true, if_false] at Ho
    wpx
    wp_apply wp_load_at g.CurrentTerm' wk wct Hk0 $$ [Hct]
    · iexact Hct
    wpx
    by_cases h2 : s.currentTerm[sint.nat wk]! = m.term
    · rw [decide_eq_true (show wct = gm.Term' by rw [sint_eq_iff, Hctv, Hmr.2.2.2.1]; exact h2)]
      rw [if_neg (by simp [h2])] at Ho
      obtain ⟨po, hpo, Ho⟩ := bind_ok (m := s.prevOk _ _) Ho
      wpx
      wp_apply wp_po p s wk gm m po $$ [Hs Hgm]
      · iframe Hs Hgm; ipureintro; exact ⟨Hk0, Hk1, hpo⟩
      wpx
      cases po
      · simp only [Bool.not_false, if_true] at Ho; cases Ho
        wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
      simp only [Bool.not_true, Bool.false_eq_true, if_false] at Ho
      obtain ⟨hfv, hhf, Ho⟩ := bind_ok (m := s.hasFirst _ _ _) Ho
      wpx
      wp_apply wp_hf p s wk gm m gm.Entries'.len hfv $$ [Hs Hgm]
      · iframe Hs Hgm; ipureintro
        refine ⟨Hk0, Hk1, by unfold bigOk; rw [hmp]; omega, by unfold bigOk; rw [Hml, hmes]; omega, by rw [Hml]; exact hhf⟩
      wpx
      cases hfv
      · simp only [Bool.not_false, if_true] at Ho; cases Ho
        wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
      simp only [Bool.not_true, Bool.false_eq_true, if_false] at Ho
      obtain ⟨sr4, hsr4, Ho⟩ := bind_ok (m := ev.src_) Ho
      rw [hsr] at hsr4; cases hsr4
      obtain ⟨rq4, hrq4, Ho⟩ := bind_ok (m := ev.req_) Ho
      rw [hrq] at hrq4; cases hrq4
      obtain ⟨af, haf, Ho⟩ := bind_ok (m := ackFact n sr rq) Ho
      obtain ⟨mv, hmv, Ho⟩ := bind_ok (m := s.moved _ ev) Ho
      wpx
      wp_apply wp_clone p s $$ [Hs] as %q Hq
      · iexact Hs
      wpx
      wp_apply wp_src e ev sr $$ [He]
      · iframe He; ipureintro; exact hsr
      wpx
      wp_apply wp_req e ev rq $$ [He] as %rp4 #Hrp4
      · iframe He; ipureintro; exact hrq
      wpx
      wp_apply wp_ack n sr rp4 rq af $$ [Hrp4] as %gaf #Hgaf
      · iframe Hrp4; ipureintro; exact ⟨hpl, hel, haf⟩
      wpx
      wp_apply wp_fa g.Msgs' s.msgs gaf af $$ [HMsgs Hgaf] as %ml #Hml2
      · iframe HMsgs Hgaf; ipureintro; exact hml
      wpx
      wp_apply wp_set_msgs q s ml _ $$ [Hq Hml2] as Hq
      · iframe Hq Hml2
      wpx
      wp_apply wp_ca p s wk gm.Term' (gm.PrevLogIndex' + gm.Entries'.len) $$ [Hs] as %cl #Hcl
      · iframe Hs; ipureintro; exact hkr
      wpx
      wp_apply wp_set_confirmed q { s with msgs := factsAdd s.msgs af } cl (s.confirmAck (sint.nat wk) (sint.Z gm.Term') (sint.Z (gm.PrevLogIndex' + gm.Entries'.len))) (by unfold State.confirmAck setConfirmed setAt; rw [if_neg (by omega), List.length_set, HWf.len_confirmed]) $$ [Hq Hcl] as Hq
      · iframe Hq Hcl
      wpx
      wp_apply wp_mv p s wk e ev mv $$ [Hs He]
      · iframe Hs He; ipureintro; exact ⟨Hk0, Hk1, hmv⟩
      wpx
      cases mv
      · simp only [Bool.not_false, if_true] at Ho; cases Ho
        wpx
        iapply HΦ; iunfold succOwn
        rw [Hmr.2.2.2.1, hlast]
        isplitr
        · ipureintro; rfl
        iexact Hq
      simp only [Bool.not_true, Bool.false_eq_true, if_false] at Ho
      obtain ⟨c, hc, Ho⟩ := bind_ok (m := ev.commit_) Ho
      wpx
      wp_apply wp_cmt e ev c $$ [He] as %wc %Hwc
      · iframe He; ipureintro; exact hc
      wpx
      by_cases h3 : c ≤ m.commit
      · rw [decide_eq_true (show sint.Z wc ≤ sint.Z gm.Commit' by rw [Hwc, Hmr.2.2.2.2.2.2.2.2.1]; exact h3)]
        rw [if_pos h3] at Ho
        obtain ⟨c2, hc2, Ho⟩ := bind_ok (m := ev.commit_) Ho
        rw [hc] at hc2; cases hc2; cases Ho
        wpx
        wp_apply wp_cmt e ev c $$ [He] as %wc2 %Hwc2
        · iframe He; ipureintro; exact hc
        wpx
        wp_apply wp_si g.CommitIndex' s.commitIndex wk wc2 $$ [HCommitIndex] as %out #Hout
        · iframe HCommitIndex; ipureintro; rw [HWf.len_commitIndex]; exact Hk1
        wpx
        wp_apply wp_set_commitIndex q { s with msgs := factsAdd s.msgs af, confirmed := (s.confirmAck (sint.nat wk) (sint.Z gm.Term') (sint.Z (gm.PrevLogIndex' + gm.Entries'.len))) } out (setInt s.commitIndex (sint.Z wk) (sint.Z wc2)) (by unfold setInt setAt; rw [if_neg (by omega), List.length_set, HWf.len_commitIndex]) $$ [Hq Hout] as Hq
        · iframe Hq Hout
        wpx
        iapply HΦ; iunfold succOwn
        rw [hk', Hmr.2.2.2.1, hlast, Hwc2]
        isplitr
        · ipureintro; rfl
        iexact Hq
      · rw [decide_eq_false (show ¬ sint.Z wc ≤ sint.Z gm.Commit' by rw [Hwc, Hmr.2.2.2.2.2.2.2.2.1]; exact h3)]
        rw [if_neg h3] at Ho
        obtain ⟨c2, hc2, Ho⟩ := bind_ok (m := ev.commit_) Ho
        rw [hc] at hc2; cases hc2
        wpx
        wp_apply wp_cmt e ev c $$ [He] as %wc2 %Hwc2
        · iframe He; ipureintro; exact hc
        wpx
        wp_apply wp_lc p s q _ wk wc2 o $$ [Hs Hq] as %q2 %ok Hq2
        · iframe Hs Hq; ipureintro
          refine ⟨Hk0, Hk1, rfl, hcb, ?_⟩
          rw [Hwc2, Hmr.2.2.2.1, hlast]; exact Ho
        wpx
        iapply HΦ; iexact Hq2
    · rw [decide_eq_false (show wct ≠ gm.Term' by rw [Ne, sint_eq_iff, Hctv, Hmr.2.2.2.1]; exact h2)]
      rw [if_pos (by simpa [bne_iff_ne] using h2)] at Ho; cases Ho
      wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
  rw [if_neg (by simpa using Hif)] at Ho
  wpx
  wp_if_destruct
  · -- snapshot
    simp only [beq_self_eq_true, if_true] at Ho
    obtain ⟨rs, hrs, Ho⟩ := bind_ok (m := ev.resp_) Ho
    obtain ⟨sc, hsc, Ho⟩ := bind_ok (m := rs.success_) Ho
    wpx
    wp_apply wp_resp e ev rs $$ [He] as %rp #Hrp
    · iframe He; ipureintro; exact hrs
    wpx
    wp_apply wp_succ rp rs sc $$ [Hrp]
    · iframe Hrp; ipureintro; exact hsc
    wpx
    cases sc
    · simp only [Bool.false_eq_true, if_false] at Ho
      obtain ⟨rs2, hrs2, Ho⟩ := bind_ok (m := ev.resp_) Ho
      rw [hrs] at hrs2; cases hrs2
      obtain ⟨t, ht, Ho⟩ := bind_ok (m := rs.term_) Ho
      wpx
      wp_apply wp_resp e ev rs $$ [He] as %rp2 #Hrp2
      · iframe He; ipureintro; exact hrs
      wpx
      wp_apply wp_rst rp2 rs t $$ [Hrp2] as %wt %Hwt
      · iframe Hrp2; ipureintro; exact ht
      wpx
      wp_apply wp_load_at g.CurrentTerm' wk wct Hk0 $$ [Hct]
      · iexact Hct
      wpx
      by_cases h1 : t ≤ s.currentTerm[sint.nat wk]!
      · rw [decide_eq_true (show sint.Z wt ≤ sint.Z wct by rw [Hwt, Hctv]; exact h1)]
        rw [if_neg (by simpa using h1)] at Ho
        wpx
        wp_apply wp_clone p s $$ [Hs] as %q Hq
        · iexact Hs
        wpx
        wp_apply wp_cm p s q s wk e ev o $$ [Hs Hq He] as %q2 %ok Hq2
        · iframe Hs Hq He; ipureintro; exact ⟨Hk0, Hk1, rfl, hcb, Ho⟩
        wpx
        iapply HΦ; iexact Hq2
      · rw [decide_eq_false (show ¬ sint.Z wt ≤ sint.Z wct by rw [Hwt, Hctv]; exact h1)]
        rw [if_pos (by simpa using h1)] at Ho; cases Ho
        wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
    simp only [if_true] at Ho
    icases pendingRO_at _ _ wk (by rw [HWf.len_pending]; exact hkr) $$ HPending with ⟨%v, #Hv, #Hpv⟩
    wpx
    wp_apply wp_load_at g.Pending' wk v Hk0 $$ [Hv]
    · iexact Hv
    wpx
    irevert Hpv
    cases hpk : s.pending[sint.nat wk]! with
    | none =>
      iintro #Hpv
      rw [hpk] at Ho; cases Ho
      iunfold factPtrRO at Hpv
      icases Hpv with %Hnull
      subst Hnull
      wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
    | some m =>
      iintro #Hpv
      rw [hpk] at Ho
      simp only at Ho
      iunfold factPtrRO at Hpv
      icases Hpv with ⟨%gm, #Hgm, #Hm⟩
      ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hgm
      rw [decide_eq_false Hnn]
      have hnb : m.NumsIn bb := State.Within.pending_at hW (by rw [HWf.len_pending]; exact hkN) hpk
      have hpl : bigOk m.prevLogIndex := numIn.lt hbb hnb.2.2.2.1
      have hel : (m.entries.length : Int) ≤ bb := by exact_mod_cast hnb.2.2.2.2.2.1.1
      unfold bigOk at hpl
      wpx
      wp_apply wp_load_at g.Pending' wk v Hk0 $$ [Hv]
      · iexact Hv
      wpx
      iunfold factRO at Hm
      icases Hm with ⟨%Hmr, #Hme⟩
      ihave %Hml := logRO_len _ _ $$ Hme
      wp_apply wp_inst gm m $$ [Hme]
      · iunfold factRO; iframe Hme; ipureintro; exact Hmr
      wpx
      cases hin : installable m
      · simp only [hin, Bool.not_false, if_true] at Ho; cases Ho
        wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
      simp only [hin, Bool.not_true, Bool.false_eq_true, if_false] at Ho
      obtain ⟨rq, hrq, Ho⟩ := bind_ok (m := ev.req_) Ho
      obtain ⟨ix, hix, Ho⟩ := bind_ok (m := rq.index_) Ho
      wpx
      wp_apply wp_req e ev rq $$ [He] as %rp2 #Hrp2
      · iframe He; ipureintro; exact hrq
      wpx
      wp_apply wp_ri rp2 rq ix $$ [Hrp2] as %wix %Hwix
      · iframe Hrp2; ipureintro; exact hix
      wpx
      by_cases hl : (m.entries.length : Int) = ix
      · rw [decide_eq_true (show gm.Entries'.len = wix by rw [sint_eq_iff, Hml, Hwix]; exact hl)]
        rw [if_neg (by simpa [bne_iff_ne] using hl)] at Ho
        wpx
        wp_apply wp_fh g.Msgs' s.msgs gm m $$ [HMsgs Hme]
        · iframe HMsgs; iunfold factRO; iframe Hme; ipureintro; exact Hmr
        wpx
        cases h1 : factsHas s.msgs m
        · simp only [h1, Bool.not_false, if_true] at Ho; cases Ho
          wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
        simp only [h1, Bool.not_true, Bool.false_eq_true, if_false] at Ho
        wpx
        wp_apply wp_load_at g.CurrentTerm' wk wct Hk0 $$ [Hct]
        · iexact Hct
        wpx
        by_cases h2 : s.currentTerm[sint.nat wk]! = m.term
        · rw [decide_eq_true (show wct = gm.Term' by rw [sint_eq_iff, Hctv, Hmr.2.2.2.1]; exact h2)]
          rw [if_neg (by simp [h2])] at Ho
          obtain ⟨hfv, hhf, Ho⟩ := bind_ok (m := s.hasFirst _ _ _) Ho
          wpx
          wp_apply wp_hf p s wk gm m gm.Entries'.len hfv $$ [Hs Hme]
          · iframe Hs; iunfold factRO; iframe Hme; ipureintro
            refine ⟨Hmr, Hk0, Hk1, by unfold bigOk; omega, by unfold bigOk; rw [Hml]; omega, by rw [Hml]; exact hhf⟩
          wpx
          cases hfv
          · simp only [Bool.not_false, if_true] at Ho; cases Ho
            wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
          simp only [Bool.not_true, Bool.false_eq_true, if_false] at Ho
          obtain ⟨mv, hmv, Ho⟩ := bind_ok (m := s.moved _ ev) Ho
          wpx
          wp_apply wp_clone p s $$ [Hs] as %q Hq
          · iexact Hs
          wpx
          wp_apply wp_fa g.Msgs' s.msgs _ { type := go!"ack", src := n, dst := m.src, term := m.term, index := m.entries.length } $$ [HMsgs] as %ml #Hml2
          · iframe HMsgs
            isplitl
            · iunfold factRO
              isplitr
              · ipureintro
                exact ⟨rfl, rfl, Hmr.2.1, Hmr.2.2.2.1, rfl, rfl, rfl, rfl, rfl, Hml⟩
              iapply logRO_nil
            ipureintro; exact hml
          wpx
          wp_apply wp_set_msgs q s ml _ $$ [Hq Hml2] as Hq
          · iframe Hq Hml2
          wpx
          wp_apply wp_ca p s wk gm.Term' gm.Entries'.len $$ [Hs] as %cl #Hcl
          · iframe Hs; ipureintro; exact hkr
          wpx
          wp_apply wp_set_confirmed q { s with msgs := factsAdd s.msgs { type := go!"ack", src := n, dst := m.src, term := m.term, index := m.entries.length } } cl (s.confirmAck (sint.nat wk) (sint.Z gm.Term') (sint.Z gm.Entries'.len)) (by unfold State.confirmAck setConfirmed setAt; rw [if_neg (by omega), List.length_set, HWf.len_confirmed]) $$ [Hq Hcl] as Hq
          · iframe Hq Hcl
          wpx
          wp_apply wp_mv p s wk e ev mv $$ [Hs He]
          · iframe Hs He; ipureintro; exact ⟨Hk0, Hk1, hmv⟩
          wpx
          cases mv
          · simp only [Bool.not_false, if_true] at Ho; cases Ho
            wpx
            iapply HΦ; iunfold succOwn
            rw [Hmr.2.2.2.1, Hml]
            isplitr
            · ipureintro; rfl
            iexact Hq
          simp only [Bool.not_true, Bool.false_eq_true, if_false] at Ho
          obtain ⟨c, hc, Ho⟩ := bind_ok (m := ev.commit_) Ho
          wpx
          wp_apply wp_cmt e ev c $$ [He] as %wc %Hwc
          · iframe He; ipureintro; exact hc
          wpx
          by_cases h3 : c ≤ m.commit
          · rw [decide_eq_true (show sint.Z wc ≤ sint.Z gm.Commit' by rw [Hwc, Hmr.2.2.2.2.2.2.2.2.1]; exact h3)]
            rw [if_pos h3] at Ho
            obtain ⟨c2, hc2, Ho⟩ := bind_ok (m := ev.commit_) Ho
            rw [hc] at hc2; cases hc2; cases Ho
            wpx
            wp_apply wp_cmt e ev c $$ [He] as %wc2 %Hwc2
            · iframe He; ipureintro; exact hc
            wpx
            wp_apply wp_si g.CommitIndex' s.commitIndex wk wc2 $$ [HCommitIndex] as %out #Hout
            · iframe HCommitIndex; ipureintro; rw [HWf.len_commitIndex]; exact Hk1
            wpx
            wp_apply wp_set_commitIndex q { s with msgs := factsAdd s.msgs { type := go!"ack", src := n, dst := m.src, term := m.term, index := m.entries.length }, confirmed := (s.confirmAck (sint.nat wk) (sint.Z gm.Term') (sint.Z gm.Entries'.len)) } out (setInt s.commitIndex (sint.Z wk) (sint.Z wc2)) (by unfold setInt setAt; rw [if_neg (by omega), List.length_set, HWf.len_commitIndex]) $$ [Hq Hout] as Hq
            · iframe Hq Hout
            wpx
            iapply HΦ; iunfold succOwn
            rw [hk', Hmr.2.2.2.1, Hml, Hwc2]
            isplitr
            · ipureintro; rfl
            iexact Hq
          · rw [decide_eq_false (show ¬ sint.Z wc ≤ sint.Z gm.Commit' by rw [Hwc, Hmr.2.2.2.2.2.2.2.2.1]; exact h3)]
            rw [if_neg h3] at Ho
            obtain ⟨c2, hc2, Ho⟩ := bind_ok (m := ev.commit_) Ho
            rw [hc] at hc2; cases hc2
            wpx
            wp_apply wp_cmt e ev c $$ [He] as %wc2 %Hwc2
            · iframe He; ipureintro; exact hc
            wpx
            wp_apply wp_lc p s q _ wk wc2 o $$ [Hs Hq] as %q2 %ok Hq2
            · iframe Hs Hq; ipureintro
              refine ⟨Hk0, Hk1, rfl, hcb, ?_⟩
              rw [Hwc2, Hmr.2.2.2.1, Hml]; exact Ho
            wpx
            iapply HΦ; iexact Hq2
        · rw [decide_eq_false (show wct ≠ gm.Term' by rw [Ne, sint_eq_iff, Hctv, Hmr.2.2.2.1]; exact h2)]
          have hb : (s.currentTerm[sint.nat wk]! != m.term) = true := by simpa [bne_iff_ne] using h2
          simp only [hb, if_true] at Ho; cases Ho
          wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
      · rw [decide_eq_false (show gm.Entries'.len ≠ wix by rw [Ne, sint_eq_iff, Hml, Hwix]; exact hl)]
        rw [if_pos (by simpa [bne_iff_ne] using hl)] at Ho; cases Ho
        wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
  rw [if_neg (by simpa using Hif)] at Ho; cases Ho
  wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl

end proof

end HraftCheck
end EtcdGrove
end Perennial

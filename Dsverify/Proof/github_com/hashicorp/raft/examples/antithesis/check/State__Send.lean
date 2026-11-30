/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.Send`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Send
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Set__Has
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__kind
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__req
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.VoteFact
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsHas
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Over
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__term
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.PreVoteFact
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__PreVoteRequest
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Fact__Equal
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SendPreVote
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__peer
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.TimeoutNowFact
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SendTimeoutNow
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__FromLed
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SendAppendWithCommit
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SnapReq
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__index
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__lastTerm
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.At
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
theorem State.Send.wp_proof
    (wp_has : Set.Has.spec (GF := GF) (hG := hG))
    (wp_idx : State.idx.spec (GF := GF) (hG := hG))
    (wp_kind : Event.kind.spec (GF := GF) (hG := hG))
    (wp_req : Event.req.spec (GF := GF) (hG := hG))
    (wp_vf : VoteFact.spec (GF := GF) (hG := hG))
    (wp_fh : factsHas.spec (GF := GF) (hG := hG))
    (wp_over : State.Over.spec (GF := GF) (hG := hG))
    (wp_rt : Req.term.spec (GF := GF) (hG := hG))
    (wp_pvf : PreVoteFact.spec (GF := GF) (hG := hG))
    (wp_pvr : State.PreVoteRequest.spec (GF := GF) (hG := hG))
    (wp_feq : Fact.Equal.spec (GF := GF) (hG := hG))
    (wp_spv : State.SendPreVote.spec (GF := GF) (hG := hG))
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_peer : Event.peer.spec (GF := GF) (hG := hG))
    (wp_tnf : TimeoutNowFact.spec (GF := GF) (hG := hG))
    (wp_stn : State.SendTimeoutNow.spec (GF := GF) (hG := hG))
    (wp_fl : State.FromLed.spec (GF := GF) (hG := hG))
    (wp_sawc : State.SendAppendWithCommit.spec (GF := GF) (hG := hG))
    (wp_sr : State.SnapReq.spec (GF := GF) (hG := hG))
    (wp_ri : Req.index.spec (GF := GF) (hG := hG))
    (wp_rlt : Req.lastTerm.spec (GF := GF) (hG := hG))
    (wp_at : At.spec (GF := GF) (hG := hG)) :
    State.Send.spec (GF := GF) (hG := hG) := by
  intro p s n e ev o
  wp_start as ⟨#Hs, #He, %Hpre⟩
  obtain ⟨Hbf, Ho⟩ := Hpre
  have Hbd := Hbf.bounded
  obtain ⟨bb, hW, hnums, hroom⟩ := Hbf
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.send at Ho
  wpx
  wp_method_call
  try wp_auto
  wp_apply wp_has g.Ready' s.ready n $$ [HReady]
  · iexact HReady
  wpx
  cases hr : s.ready.has n
  · rw [hr] at Ho; simp only [Bool.not_false, if_true] at Ho; cases Ho
    wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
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
  wpx
  wp_apply wp_kind e ev kd $$ [He]
  · iframe He; ipureintro; exact hkd
  wpx
  wp_if_destruct
  · -- vote
    simp only [beq_self_eq_true, if_true] at Ho
    obtain ⟨rq, hrq, Ho⟩ := bind_ok (m := ev.req_) Ho
    obtain ⟨f, hf, Ho⟩ := bind_ok (m := voteFact n rq) Ho
    obtain ⟨rq2, hrq2, Ho⟩ := bind_ok (m := ev.req_) Ho
    rw [hrq] at hrq2; cases hrq2
    obtain ⟨t, ht, Ho⟩ := bind_ok (m := rq.term_) Ho
    wpx
    wp_apply wp_req e ev rq $$ [He] as %rp #Hrp
    · iframe He; ipureintro; exact hrq
    wpx
    wp_apply wp_vf n rp rq f $$ [Hrp] as %gf #Hgf
    · iframe Hrp; ipureintro; exact hf
    wpx
    wp_apply wp_fh g.Msgs' s.msgs gf f $$ [HMsgs Hgf]
    · iframe HMsgs Hgf
    wpx
    wp_apply wp_req e ev rq $$ [He] as %rp2 #Hrp2
    · iframe He; ipureintro; exact hrq
    wpx
    wp_apply wp_rt rp2 rq t $$ [Hrp2] as %wt %Hwt
    · iframe Hrp2; ipureintro; exact ht
    wpx
    wp_apply wp_over p s wt $$ [Hs]
    · iexact Hs
    rw [Hwt]
    wpx
    cases h1 : factsHas s.msgs f <;> cases h2 : s.over t <;> simp only [h1, h2, Bool.or_false, Bool.or_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true] at Ho <;> cases Ho
    · wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
    all_goals
      wpx
      wp_apply wp_clone p s $$ [Hs] as %q Hq
      · iexact Hs
      wpx
      iapply HΦ; iunfold succOwn; isplitr
      · ipureintro; rfl
      iexact Hq
  rw [if_neg (by simpa using Hif)] at Ho
  wpx
  wp_if_destruct
  · -- prevote
    simp only [beq_self_eq_true, if_true] at Ho
    iunfold configRO at HCfg
    icases HCfg with ⟨%gc, #Hgc, #Hsrv, %Hcr⟩
    iStructNamed Hgc
    wpx
    rw [Hcr.2.1]
    cases hpv : s.cfg.preVote
    · simp only [hpv, Bool.not_false, if_true] at Ho; cases Ho
      wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
    simp only [hpv, Bool.not_true, Bool.false_eq_true, if_false] at Ho
    obtain ⟨rq, hrq, Ho⟩ := bind_ok (m := ev.req_) Ho
    obtain ⟨f, hf, Ho⟩ := bind_ok (m := preVoteFact n rq) Ho
    wpx
    wp_apply wp_req e ev rq $$ [He] as %rp #Hrp
    · iframe He; ipureintro; exact hrq
    wpx
    wp_apply wp_pvf n rp rq f $$ [Hrp] as %gf #Hgf
    · iframe Hrp; ipureintro; exact hf
    wpx
    wp_apply wp_fh g.Msgs' s.msgs gf f $$ [HMsgs Hgf]
    · iframe HMsgs Hgf
    wpx
    have hkN : sint.nat wk < s.cfg.server.length := by have := sint_nat_cast Hk0; omega
    cases hfh : factsHas s.msgs f
    · simp only [hfh, Bool.not_false, Bool.true_and] at Ho
      icases strsRO_at _ _ wk (by rw [HWf.len_role]; exact ⟨Hk0, Hk1⟩) $$ HRole with #Hrl
      wpx
      wp_apply wp_load_at g.Role' wk _ Hk0 $$ [Hrl]
      · iexact Hrl
      wpx
      rw [← hkn] at Ho
      by_cases hc : s.role[sint.nat wk]! = go!"candidate"
      · rw [decide_eq_true hc]
        icases intsRO_at _ _ wk (by rw [HWf.len_currentTerm]; exact ⟨Hk0, Hk1⟩) $$ HCurrentTerm with ⟨%wct, #Hct, %Hctv⟩
        have hctb : bigOk (sint.Z wct) := by
          rw [Hctv]; exact numIn.lt (by have := hroom; omega) (hW.currentTerm _ (getElem!_mem (by rw [HWf.len_currentTerm]; exact hkN)))
        unfold bigOk at hctb
        wpx
        wp_apply wp_load_at g.CurrentTerm' wk wct Hk0 $$ [Hct]
        · iexact Hct
        wpx
        have h1 : sint.Z (wct + W64 1) = sint.Z wct + 1 := sint_add (by rw [sint_one]; omega) (by rw [sint_one]; omega)
        wp_apply wp_pvr p s wk (wct + W64 1) $$ [Hs] as %gf2 #Hgf2
        · iframe Hs; ipureintro; exact ⟨Hk0, Hk1⟩
        wpx
        wp_method_call
        try wp_auto
        wp_apply wp_feq gf f gf2 _ $$ [Hgf Hgf2]
        · iframe Hgf Hgf2
        wpx
        rw [h1, Hctv] at *
        cases heq : f.equal (s.preVoteRequest (sint.nat wk) (s.currentTerm[sint.nat wk]! + 1))
        · simp only [heq, hc, candidate, beq_self_eq_true, Bool.and_false, Bool.false_eq_true, if_false] at Ho; cases Ho
          wpx
          wp_apply wp_clone p s $$ [Hs] as %q Hq
          · iexact Hs
          wpx
          iapply HΦ; iunfold succOwn; isplitr
          · ipureintro; rfl
          iexact Hq
        · simp only [heq, hc, candidate, beq_self_eq_true, Bool.and_true, if_true] at Ho; cases Ho
          wpx
          wp_apply wp_spv p s wk $$ [Hs] as %q %ok Hq
          · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, Hbd⟩
          wpx
          iapply HΦ; iexact Hq
      · rw [decide_eq_false hc]
        have : (s.role[sint.nat wk]! == candidate) = false := by simpa [candidate] using hc
        simp only [this, Bool.false_and, Bool.false_eq_true, if_false] at Ho; cases Ho
        wpx
        wp_apply wp_clone p s $$ [Hs] as %q Hq
        · iexact Hs
        wpx
        iapply HΦ; iunfold succOwn; isplitr
        · ipureintro; rfl
        iexact Hq
    · simp only [hfh, Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false] at Ho; cases Ho
      wpx
      wp_apply wp_clone p s $$ [Hs] as %q Hq
      · iexact Hs
      wpx
      iapply HΦ; iunfold succOwn; isplitr
      · ipureintro; rfl
      iexact Hq
  rw [if_neg (by simpa using Hif)] at Ho
  wpx
  wp_if_destruct
  · -- timeoutnow
    simp only [beq_self_eq_true, if_true] at Ho
    obtain ⟨pe, hpe, Ho⟩ := bind_ok (m := ev.peer_) Ho
    wpx
    wp_apply wp_peer e ev pe $$ [He]
    · iframe He; ipureintro; exact hpe
    wpx
    wp_apply wp_tnf n pe as %gt #Hgt
    wpx
    wp_apply wp_fh g.Msgs' s.msgs gt _ $$ [HMsgs Hgt]
    · iframe HMsgs Hgt
    wpx
    cases hfh : factsHas s.msgs (timeoutNowFact n pe)
    · simp only [hfh, Bool.false_eq_true, if_false] at Ho
      obtain ⟨pe2, hpe2, Ho⟩ := bind_ok (m := ev.peer_) Ho
      rw [hpe] at hpe2; cases hpe2; cases Ho
      wpx
      wp_apply wp_peer e ev pe $$ [He]
      · iframe He; ipureintro; exact hpe
      wpx
      wp_apply wp_stn p s wk pe _ $$ [Hs] as %q %ok Hq
      · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, Hbd, by rw [hkn]⟩
      wpx
      iapply HΦ; iexact Hq
    · simp only [hfh, if_true] at Ho; cases Ho
      wpx
      wp_apply wp_clone p s $$ [Hs] as %q Hq
      · iexact Hs
      wpx
      iapply HΦ; iunfold succOwn; isplitr
      · ipureintro; rfl
      iexact Hq
  rw [if_neg (by simpa using Hif)] at Ho
  wpx
  by_cases hha : (kd = go!"heartbeat") ∨ (kd = go!"append")
  · have hc : ((kd == go!"heartbeat") || (kd == go!"append")) = true := by rcases hha with h | h <;> simp [h]
    rw [if_pos hc] at Ho
    rcases hha with h | h
    · subst h
      wpx
      obtain ⟨rq, hrq, Ho⟩ := bind_ok (m := ev.req_) Ho
      have hrqe : rq = ev.req := (need_pure_ok hrq).2
      have hpl : numOk rq.prevLogIndex := by rw [hrqe]; exact hnums.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
      have hel : (rq.entries.length : Int) < numBound := by
        rw [hrqe]; have : ev.req.entries.length ≤ ev.weight := by unfold Event.weight Event.size; omega
        omega
      obtain ⟨t, ht, Ho⟩ := bind_ok (m := rq.term_) Ho
      wpx
      wp_apply wp_req e ev rq $$ [He] as %rp #Hrp
      · iframe He; ipureintro; exact hrq
      wpx
      wp_apply wp_rt rp rq t $$ [Hrp] as %wt %Hwt
      · iframe Hrp; ipureintro; exact ht
      wpx
      wp_apply wp_over p s wt $$ [Hs]
      · iexact Hs
      rw [Hwt]
      wpx
      cases hov : s.over t
      · simp only [hov, Bool.false_eq_true, if_false] at Ho
        obtain ⟨rq2, hrq2, Ho⟩ := bind_ok (m := ev.req_) Ho
        rw [hrq] at hrq2; cases hrq2
        obtain ⟨fl, hfl, Ho⟩ := bind_ok (m := s.fromLed n ev rq) Ho
        wpx
        wp_apply wp_req e ev rq $$ [He] as %rp2 #Hrp2
        · iframe He; ipureintro; exact hrq
        wpx
        wp_apply wp_fl p s n e ev rp2 rq fl $$ [Hs He Hrp2]
        · iframe Hs He Hrp2; ipureintro; exact ⟨Hbd, hpl, hel, hfl⟩
        wpx
        cases fl
        · simp only [Bool.not_false, if_true] at Ho; cases Ho
          wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
        simp only [Bool.not_true, Bool.false_eq_true, if_false] at Ho
        obtain ⟨pe, hpe, Ho⟩ := bind_ok (m := ev.peer_) Ho
        obtain ⟨rq3, hrq3, Ho⟩ := bind_ok (m := ev.req_) Ho
        rw [hrq] at hrq3; cases hrq3
        obtain ⟨s', hs', Ho⟩ := bind_ok (m := s.sendAppendWithCommit n pe rq) Ho
        cases Ho
        wpx
        wp_apply wp_peer e ev pe $$ [He]
        · iframe He; ipureintro; exact hpe
        wpx
        wp_apply wp_req e ev rq $$ [He] as %rp3 #Hrp3
        · iframe He; ipureintro; exact hrq
        wpx
        wp_apply wp_sawc p s n pe rp3 rq s' $$ [Hs Hrp3] as %q Hq
        · iframe Hs Hrp3; ipureintro; exact ⟨Hbd, hpl, hel, hs'⟩
        wpx
        iapply HΦ; iunfold succOwn; isplitr
        · ipureintro; rfl
        iexact Hq
      · simp only [hov, if_true] at Ho; cases Ho
        wpx
        wp_apply wp_clone p s $$ [Hs] as %q Hq
        · iexact Hs
        wpx
        iapply HΦ; iunfold succOwn; isplitr
        · ipureintro; rfl
        iexact Hq
    · subst h
      wpx
      obtain ⟨rq, hrq, Ho⟩ := bind_ok (m := ev.req_) Ho
      have hrqe : rq = ev.req := (need_pure_ok hrq).2
      have hpl : numOk rq.prevLogIndex := by rw [hrqe]; exact hnums.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
      have hel : (rq.entries.length : Int) < numBound := by
        rw [hrqe]; have : ev.req.entries.length ≤ ev.weight := by unfold Event.weight Event.size; omega
        omega
      obtain ⟨t, ht, Ho⟩ := bind_ok (m := rq.term_) Ho
      wpx
      wp_apply wp_req e ev rq $$ [He] as %rp #Hrp
      · iframe He; ipureintro; exact hrq
      wpx
      wp_apply wp_rt rp rq t $$ [Hrp] as %wt %Hwt
      · iframe Hrp; ipureintro; exact ht
      wpx
      wp_apply wp_over p s wt $$ [Hs]
      · iexact Hs
      rw [Hwt]
      wpx
      cases hov : s.over t
      · simp only [hov, Bool.false_eq_true, if_false] at Ho
        obtain ⟨rq2, hrq2, Ho⟩ := bind_ok (m := ev.req_) Ho
        rw [hrq] at hrq2; cases hrq2
        obtain ⟨fl, hfl, Ho⟩ := bind_ok (m := s.fromLed n ev rq) Ho
        wpx
        wp_apply wp_req e ev rq $$ [He] as %rp2 #Hrp2
        · iframe He; ipureintro; exact hrq
        wpx
        wp_apply wp_fl p s n e ev rp2 rq fl $$ [Hs He Hrp2]
        · iframe Hs He Hrp2; ipureintro; exact ⟨Hbd, hpl, hel, hfl⟩
        wpx
        cases fl
        · simp only [Bool.not_false, if_true] at Ho; cases Ho
          wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
        simp only [Bool.not_true, Bool.false_eq_true, if_false] at Ho
        obtain ⟨pe, hpe, Ho⟩ := bind_ok (m := ev.peer_) Ho
        obtain ⟨rq3, hrq3, Ho⟩ := bind_ok (m := ev.req_) Ho
        rw [hrq] at hrq3; cases hrq3
        obtain ⟨s', hs', Ho⟩ := bind_ok (m := s.sendAppendWithCommit n pe rq) Ho
        cases Ho
        wpx
        wp_apply wp_peer e ev pe $$ [He]
        · iframe He; ipureintro; exact hpe
        wpx
        wp_apply wp_req e ev rq $$ [He] as %rp3 #Hrp3
        · iframe He; ipureintro; exact hrq
        wpx
        wp_apply wp_sawc p s n pe rp3 rq s' $$ [Hs Hrp3] as %q Hq
        · iframe Hs Hrp3; ipureintro; exact ⟨Hbd, hpl, hel, hs'⟩
        wpx
        iapply HΦ; iunfold succOwn; isplitr
        · ipureintro; rfl
        iexact Hq
      · simp only [hov, if_true] at Ho; cases Ho
        wpx
        wp_apply wp_clone p s $$ [Hs] as %q Hq
        · iexact Hs
        wpx
        iapply HΦ; iunfold succOwn; isplitr
        · ipureintro; rfl
        iexact Hq
  · have hc : ((kd == go!"heartbeat") || (kd == go!"append")) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨fun h => hha (.inl h), fun h => hha (.inr h)⟩
    rw [if_neg (by simp [hc])] at Ho
    rw [decide_eq_false (fun h => hha (.inl h))]
    wpx
    rw [decide_eq_false (fun h => hha (.inr h))]
    wpx
    wp_if_destruct
    · -- snapshot
      simp only [beq_self_eq_true, if_true] at Ho
      obtain ⟨rq, hrq, Ho⟩ := bind_ok (m := ev.req_) Ho
      obtain ⟨t, ht, Ho⟩ := bind_ok (m := rq.term_) Ho
      have hrqe : rq = ev.req := (need_pure_ok hrq).2
      wpx
      wp_apply wp_req e ev rq $$ [He] as %rp #Hrp
      · iframe He; ipureintro; exact hrq
      wpx
      wp_apply wp_rt rp rq t $$ [Hrp] as %wt %Hwt
      · iframe Hrp; ipureintro; exact ht
      wpx
      wp_apply wp_over p s wt $$ [Hs]
      · iexact Hs
      rw [Hwt]
      wpx
      cases hov : s.over t
      · simp only [hov, Bool.false_eq_true, if_false] at Ho
        obtain ⟨rq2, hrq2, Ho⟩ := bind_ok (m := ev.req_) Ho
        rw [hrq] at hrq2; cases hrq2
        obtain ⟨r, hr', Ho⟩ := bind_ok (m := s.snapReq rq) Ho
        obtain ⟨rq3, hrq3, Ho⟩ := bind_ok (m := ev.req_) Ho
        rw [hrq] at hrq3; cases hrq3
        obtain ⟨ix, hix, Ho⟩ := bind_ok (m := rq.index_) Ho
        have hixb : numOk ix := by rw [(need_pure_ok hix).2, hrqe]; exact hnums.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
        wpx
        wp_apply wp_req e ev rq $$ [He] as %rp2 #Hrp2
        · iframe He; ipureintro; exact hrq
        wpx
        wp_apply wp_sr p s rp2 rq r $$ [Hs Hrp2] as %rr Hrr
        · iframe Hs Hrp2; ipureintro; exact hr'
        ihave Hrr2 := reqPtrOwn_persist rr r $$ Hrr
        imod Hrr2 with #Hrr2
        ihave #Hrr3 := Hrr2
        iunfold reqPtrRO at Hrr3
        icases Hrr3 with ⟨%gr, #Hgr, #Hgrr⟩
        iStructNamed Hgr
        iunfold reqRO at Hgrr
        icases Hgrr with ⟨%Hgrv, #Hge⟩
        ihave %Hgel := logRO_len _ _ $$ Hge
        wpx
        wp_apply wp_req e ev rq $$ [He] as %rp3 #Hrp3
        · iframe He; ipureintro; exact hrq
        wpx
        wp_apply wp_ri rp3 rq ix $$ [Hrp3] as %wix %Hwix
        · iframe Hrp3; ipureintro; exact hix
        wpx
        have hN := numBound_eq
        unfold numOk at hixb
        by_cases hl : (r.entries.length : Int) = ix
        · rw [decide_eq_true (show gr.Entries'.len = wix by rw [sint_eq_iff, Hgel, Hwix]; exact hl)]
          rw [if_neg (by simpa [bne_iff_ne] using hl)] at Ho
          obtain ⟨rq4, hrq4, Ho⟩ := bind_ok (m := ev.req_) Ho
          rw [hrq] at hrq4; cases hrq4
          obtain ⟨ix2, hix2, Ho⟩ := bind_ok (m := rq.index_) Ho
          rw [hix] at hix2; cases hix2
          wpx
          wp_apply wp_req e ev rq $$ [He] as %rp4 #Hrp4
          · iframe He; ipureintro; exact hrq
          wpx
          wp_apply wp_ri rp4 rq ix $$ [Hrp4] as %wix4 %Hwix4
          · iframe Hrp4; ipureintro; exact hix
          wpx
          by_cases h1 : ix ≥ 1
          · rw [decide_eq_true (show sint.Z (W64 1) ≤ sint.Z wix4 by rw [sint_one, Hwix4]; exact h1)]
            rw [if_neg (by simpa using h1)] at Ho
            obtain ⟨rq5, hrq5, Ho⟩ := bind_ok (m := ev.req_) Ho
            rw [hrq] at hrq5; cases hrq5
            obtain ⟨ix3, hix3, Ho⟩ := bind_ok (m := rq.index_) Ho
            rw [hix] at hix3; cases hix3
            obtain ⟨en, hen, Ho⟩ := bind_ok (m := atE r.entries ix) Ho
            obtain ⟨rq6, hrq6, Ho⟩ := bind_ok (m := ev.req_) Ho
            rw [hrq] at hrq6; cases hrq6
            obtain ⟨lt, hlt, Ho⟩ := bind_ok (m := rq.lastTerm_) Ho
            wpx
            wp_apply wp_req e ev rq $$ [He] as %rp5 #Hrp5
            · iframe He; ipureintro; exact hrq
            wpx
            wp_apply wp_ri rp5 rq ix $$ [Hrp5] as %wix5 %Hwix5
            · iframe Hrp5; ipureintro; exact hix
            wpx
            wp_apply wp_at gr.Entries' r.entries wix5 en $$ [Hge] as %ge %Hgen
            · iframe Hge; ipureintro; rw [Hwix5]; exact hen
            wpx
            wp_apply wp_req e ev rq $$ [He] as %rp6 #Hrp6
            · iframe He; ipureintro; exact hrq
            wpx
            wp_apply wp_rlt rp6 rq lt $$ [Hrp6] as %wlt %Hwlt
            · iframe Hrp6; ipureintro; exact hlt
            wpx
            by_cases h2 : en.term = lt
            · rw [decide_eq_true (show ge.Term' = wlt by rw [sint_eq_iff, Hgen.1, Hwlt]; exact h2)]
              rw [if_neg (by simpa [bne_iff_ne] using h2)] at Ho
              obtain ⟨fl, hfl, Ho⟩ := bind_ok (m := s.fromLed n ev r) Ho
              have hpl0 : numOk r.prevLogIndex := by rw [State.snapReq_prevLogIndex hr']; unfold numOk; omega
              have hel0 : (r.entries.length : Int) < numBound := by rw [hl, hN]; omega
              wpx
              wp_apply wp_fl p s n e ev rr r fl $$ [Hs He Hrr2]
              · iframe Hs He Hrr2; ipureintro; exact ⟨Hbd, hpl0, hel0, hfl⟩
              wpx
              cases fl
              · simp only [Bool.not_false, if_true] at Ho; cases Ho
                wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
              simp only [Bool.not_true, Bool.false_eq_true, if_false] at Ho
              obtain ⟨pe, hpe, Ho⟩ := bind_ok (m := ev.peer_) Ho
              obtain ⟨s', hs', Ho⟩ := bind_ok (m := s.sendAppendWithCommit n pe r) Ho
              cases Ho
              wpx
              wp_apply wp_peer e ev pe $$ [He]
              · iframe He; ipureintro; exact hpe
              wpx
              wp_apply wp_sawc p s n pe rr r s' $$ [Hs Hrr2] as %q Hq
              · iframe Hs Hrr2; ipureintro; exact ⟨Hbd, hpl0, hel0, hs'⟩
              wpx
              iapply HΦ; iunfold succOwn; isplitr
              · ipureintro; rfl
              iexact Hq
            · rw [decide_eq_false (show ge.Term' ≠ wlt by rw [Ne, sint_eq_iff, Hgen.1, Hwlt]; exact h2)]
              rw [if_pos (by simpa [bne_iff_ne] using h2)] at Ho; cases Ho
              wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
          · rw [decide_eq_false (show ¬ sint.Z (W64 1) ≤ sint.Z wix4 by rw [sint_one, Hwix4]; exact h1)]
            rw [if_pos (by simpa using h1)] at Ho; cases Ho
            wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
        · rw [decide_eq_false (show gr.Entries'.len ≠ wix by rw [Ne, sint_eq_iff, Hgel, Hwix]; exact hl)]
          rw [if_pos (by simpa [bne_iff_ne] using hl)] at Ho; cases Ho
          wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
      · simp only [hov, if_true] at Ho; cases Ho
        wpx
        wp_apply wp_clone p s $$ [Hs] as %q Hq
        · iexact Hs
        wpx
        iapply HΦ; iunfold succOwn; isplitr
        · ipureintro; rfl
        iexact Hq
    · rw [if_neg (by simpa using Hif)] at Ho; cases Ho
      wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl

end proof

end HraftCheck
end EtcdGrove
end Perennial

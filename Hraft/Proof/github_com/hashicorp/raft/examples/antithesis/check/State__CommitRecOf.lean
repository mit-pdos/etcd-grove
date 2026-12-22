/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.CommitRecOf`.
-/
module

public import Proof.AbstractBullets
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__CommitRecOf
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__e
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__kind
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Over
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__req
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__term
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.TermLogs__Get
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__commit
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SendCommits
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LedRec
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SnapReq
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Set__Has
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__commit
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__resp
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Resp__success
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__index
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LateApply
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__ApplyFollows
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsP2Laws

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -8% of this module's CPU (2026-12-22; notes/STATUS.md, "Build performance (2026-12-22)").
set_option abstractBullets 20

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

theorem commitRecRel_zero : commitRecRel (zero_val G.CommitRec) {} := by
  unfold commitRecRel
  exact ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
set_option goose.wp.extras false in
theorem State.CommitRecOf.wp_proof
    (wp_e : Event.e.spec (GF := GF) (hG := hG))
    (wp_kind : Event.kind.spec (GF := GF) (hG := hG))
    (wp_over : State.Over.spec (GF := GF) (hG := hG))
    (wp_req : Event.req.spec (GF := GF) (hG := hG))
    (wp_rt : Req.term.spec (GF := GF) (hG := hG))
    (wp_tlg : TermLogs.Get.spec (GF := GF) (hG := hG))
    (wp_rc : Req.commit.spec (GF := GF) (hG := hG))
    (wp_sc : State.SendCommits.spec (GF := GF) (hG := hG))
    (wp_idx : State.idx.spec (GF := GF) (hG := hG))
    (wp_lr : State.LedRec.spec (GF := GF) (hG := hG))
    (wp_sr : State.SnapReq.spec (GF := GF) (hG := hG))
    (wp_has : Set.Has.spec (GF := GF) (hG := hG))
    (wp_commit : Event.commit.spec (GF := GF) (hG := hG))
    (wp_resp : Event.resp.spec (GF := GF) (hG := hG))
    (wp_succ : Resp.success.spec (GF := GF) (hG := hG))
    (wp_ri : Req.index.spec (GF := GF) (hG := hG))
    (wp_la : State.LateApply.spec (GF := GF) (hG := hG))
    (wp_af : State.ApplyFollows.spec (GF := GF) (hG := hG)) :
    State.CommitRecOf.spec (GF := GF) (hG := hG) := by
  intro p s n e ev r
  wp_start as ⟨#Hs, #He, %Hpre⟩
  obtain ⟨Hbf, hr⟩ := Hpre
  have Hbd := Hbf.bounded
  obtain ⟨bb, hW, hnums, hroom⟩ := Hbf
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.commitRecOf at hr
  obtain ⟨x, hx, hr⟩ := bind_ok (m := ev.e_) hr
  wpx
  wp_apply wp_e e ev x $$ [He]
  · iframe He; ipureintro; exact hx
  wpx
  wp_if_destruct
  · simp only [beq_self_eq_true, pure_ok, andM_ok_true] at hr
    cases hkd : ev.kind_ with
    | error _ => simp [hkd, orM] at hr
    | ok kd =>
    simp only [hkd, ok_bind, pure_ok] at hr
    wpx
    wp_apply wp_kind e ev kd $$ [He]
    · iframe He; ipureintro; exact hkd
    wpx
    wp_if_destruct
    · simp only [beq_self_eq_true, orM_ok_true, ok_bind, ite_true] at hr
      wpx
      cases hrq : ev.req_ with
      | error _ => simp [hrq] at hr
      | ok rq =>
      cases ht : rq.term_ with
      | error _ => simp [hrq, ht] at hr
      | ok t =>
      simp only [hrq, ht, ok_bind] at hr
      wp_apply wp_req e ev rq $$ [He] as %rp #Hrp
      · iframe He; ipureintro; exact hrq
      wpx
      wp_apply wp_rt rp rq t $$ [Hrp] as %wt %Hwt
      · iframe Hrp; ipureintro; exact ht
      wpx
      wp_apply wp_over p s wt $$ [Hs]
      · iexact Hs
      rw [Hwt]
      cases hov : s.over t
      · simp only [hov, Bool.false_eq_true, ite_false] at hr
        cases hll : s.ledLog.get t with
        | error _ => simp [hll] at hr
        | ok ll =>
        cases hc : rq.commit_ with
        | error _ => simp [hll, hc] at hr
        | ok c =>
        simp only [hll, hc, ok_bind] at hr
        cases hsc : s.sendCommits ll c t with
        | error _ => simp [hsc] at hr
        | ok b =>
        simp only [hsc, ok_bind] at hr
        wpx
        wp_apply wp_req e ev rq $$ [He] as %rp2 #Hrp2
        · iframe He; ipureintro; exact hrq
        wpx
        wp_apply wp_rt rp2 rq t $$ [Hrp2] as %wt2 %Hwt2
        · iframe Hrp2; ipureintro; exact ht
        wpx
        wp_method_call
        try wp_auto
        wp_apply wp_tlg g.LedLog' s.ledLog wt2 ll $$ [HLedLog] as %u #Hu
        · iframe HLedLog; ipureintro; rw [Hwt2]; exact hll
        wpx
        wp_apply wp_req e ev rq $$ [He] as %rp3 #Hrp3
        · iframe He; ipureintro; exact hrq
        wpx
        wp_apply wp_rc rp3 rq c $$ [Hrp3] as %wc %Hwc
        · iframe Hrp3; ipureintro; exact hc
        wpx
        wp_apply wp_req e ev rq $$ [He] as %rp4 #Hrp4
        · iframe He; ipureintro; exact hrq
        wpx
        wp_apply wp_rt rp4 rq t $$ [Hrp4] as %wt3 %Hwt3
        · iframe Hrp4; ipureintro; exact ht
        wpx
        wp_apply wp_sc p s u ll wc wt3 b $$ [Hs Hu]
        · iframe Hs Hu; ipureintro; rw [Hwc, Hwt3]; exact hsc
        wpx
        cases b
        · simp only [Bool.false_eq_true, ite_false] at hr
          cases hr
          wpx
          iapply HΦ
          ipureintro
          exact commitRecRel_zero
        · simp only [ite_true] at hr
          obtain ⟨k, hk, hr⟩ := bind_ok (m := s.idx n) hr
          wpx
          wp_apply wp_idx p s n k $$ [Hs] as %wk %Hwk
          · iframe Hs; ipureintro; exact hk
          obtain ⟨Hwk1, Hwk2⟩ := Hwk
          have Hk0 : 0 ≤ sint.Z wk := by omega
          have hkn : sint.nat wk = k := by have := sint_nat_cast Hk0; omega
          have Hk1 : sint.Z wk < s.cfg.server.length := by rw [Hwk1]; exact_mod_cast Hwk2
          wpx
          wp_apply wp_req e ev rq $$ [He] as %rp5 #Hrp5
          · iframe He; ipureintro; exact hrq
          wpx
          wp_apply wp_rc rp5 rq c $$ [Hrp5] as %wc2 %Hwc2
          · iframe Hrp5; ipureintro; exact hc
          wpx
          wp_apply wp_lr p s wk wc2 r $$ [Hs] as %gr %Hgr
          · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, by rw [hkn, Hwc2]; exact hr⟩
          wpx
          iapply HΦ
          ipureintro
          exact Hgr
      · simp only [hov, ite_true] at hr
        cases hr
        wpx
        iapply HΦ
        ipureintro
        exact commitRecRel_zero
    · have hnhb := beq_of_ne' Hif
      simp only [hnhb, orM_ok_false, ok_bind] at hr
      wpx
      wp_apply wp_kind e ev kd $$ [He]
      · iframe He; ipureintro; exact hkd
      wpx
      wp_if_destruct
      · simp only [beq_self_eq_true, ite_true] at hr
        wpx
        cases hrq : ev.req_ with
        | error _ => simp [hrq] at hr
        | ok rq =>
        cases ht : rq.term_ with
        | error _ => simp [hrq, ht] at hr
        | ok t =>
        simp only [hrq, ht, ok_bind] at hr
        wp_apply wp_req e ev rq $$ [He] as %rp #Hrp
        · iframe He; ipureintro; exact hrq
        wpx
        wp_apply wp_rt rp rq t $$ [Hrp] as %wt %Hwt
        · iframe Hrp; ipureintro; exact ht
        wpx
        wp_apply wp_over p s wt $$ [Hs]
        · iexact Hs
        rw [Hwt]
        cases hov : s.over t
        · simp only [hov, Bool.false_eq_true, ite_false] at hr
          cases hll : s.ledLog.get t with
          | error _ => simp [hll] at hr
          | ok ll =>
          cases hc : rq.commit_ with
          | error _ => simp [hll, hc] at hr
          | ok c =>
          simp only [hll, hc, ok_bind] at hr
          cases hsc : s.sendCommits ll c t with
          | error _ => simp [hsc] at hr
          | ok b =>
          simp only [hsc, ok_bind] at hr
          wpx
          wp_apply wp_req e ev rq $$ [He] as %rp2 #Hrp2
          · iframe He; ipureintro; exact hrq
          wpx
          wp_apply wp_rt rp2 rq t $$ [Hrp2] as %wt2 %Hwt2
          · iframe Hrp2; ipureintro; exact ht
          wpx
          wp_method_call
          try wp_auto
          wp_apply wp_tlg g.LedLog' s.ledLog wt2 ll $$ [HLedLog] as %u #Hu
          · iframe HLedLog; ipureintro; rw [Hwt2]; exact hll
          wpx
          wp_apply wp_req e ev rq $$ [He] as %rp3 #Hrp3
          · iframe He; ipureintro; exact hrq
          wpx
          wp_apply wp_rc rp3 rq c $$ [Hrp3] as %wc %Hwc
          · iframe Hrp3; ipureintro; exact hc
          wpx
          wp_apply wp_req e ev rq $$ [He] as %rp4 #Hrp4
          · iframe He; ipureintro; exact hrq
          wpx
          wp_apply wp_rt rp4 rq t $$ [Hrp4] as %wt3 %Hwt3
          · iframe Hrp4; ipureintro; exact ht
          wpx
          wp_apply wp_sc p s u ll wc wt3 b $$ [Hs Hu]
          · iframe Hs Hu; ipureintro; rw [Hwc, Hwt3]; exact hsc
          wpx
          cases b
          · simp only [Bool.false_eq_true, ite_false] at hr
            cases hr
            wpx
            iapply HΦ
            ipureintro
            exact commitRecRel_zero
          · simp only [ite_true] at hr
            obtain ⟨k, hk, hr⟩ := bind_ok (m := s.idx n) hr
            wpx
            wp_apply wp_idx p s n k $$ [Hs] as %wk %Hwk
            · iframe Hs; ipureintro; exact hk
            obtain ⟨Hwk1, Hwk2⟩ := Hwk
            have Hk0 : 0 ≤ sint.Z wk := by omega
            have hkn : sint.nat wk = k := by have := sint_nat_cast Hk0; omega
            have Hk1 : sint.Z wk < s.cfg.server.length := by rw [Hwk1]; exact_mod_cast Hwk2
            wpx
            wp_apply wp_req e ev rq $$ [He] as %rp5 #Hrp5
            · iframe He; ipureintro; exact hrq
            wpx
            wp_apply wp_rc rp5 rq c $$ [Hrp5] as %wc2 %Hwc2
            · iframe Hrp5; ipureintro; exact hc
            wpx
            wp_apply wp_lr p s wk wc2 r $$ [Hs] as %gr %Hgr
            · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, by rw [hkn, Hwc2]; exact hr⟩
            wpx
            iapply HΦ
            ipureintro
            exact Hgr
        · simp only [hov, ite_true] at hr
          cases hr
          wpx
          iapply HΦ
          ipureintro
          exact commitRecRel_zero
      · have hnap := beq_of_ne' Hif
        simp only [hnap, Bool.false_eq_true, ite_false, beq_self_eq_true, pure_ok, andM_ok_true, hkd, ok_bind] at hr
        wpx
        wpx
        wp_apply wp_kind e ev kd $$ [He]
        · iframe He; ipureintro; exact hkd
        wpx
        wp_if_destruct
        · simp only [beq_self_eq_true, ite_true] at hr
          wpx
          cases hrq : ev.req_ with
          | error _ => simp [hrq] at hr
          | ok rq =>
          cases ht : rq.term_ with
          | error _ => simp [hrq, ht] at hr
          | ok t =>
          simp only [hrq, ht, ok_bind] at hr
          wp_apply wp_req e ev rq $$ [He] as %rp #Hrp
          · iframe He; ipureintro; exact hrq
          wpx
          wp_apply wp_rt rp rq t $$ [Hrp] as %wt %Hwt
          · iframe Hrp; ipureintro; exact ht
          wpx
          wp_apply wp_over p s wt $$ [Hs]
          · iexact Hs
          rw [Hwt]
          cases hov : s.over t
          · simp only [hov, Bool.false_eq_true, ite_false] at hr
            cases hsr : s.snapReq rq with
            | error _ => simp [hsr] at hr
            | ok rr =>
            simp only [hsr, ok_bind] at hr
            cases hll : s.ledLog.get rr.term with
            | error _ => simp [hll] at hr
            | ok ll =>
            simp only [hll, ok_bind] at hr
            cases hsc : s.sendCommits ll rr.commit rr.term with
            | error _ => simp [hsc] at hr
            | ok b =>
            simp only [hsc, ok_bind] at hr
            wpx
            wp_apply wp_req e ev rq $$ [He] as %rp2 #Hrp2
            · iframe He; ipureintro; exact hrq
            wpx
            wp_apply wp_sr p s rp2 rq rr $$ [Hs Hrp2] as %ru Hru
            · iframe Hs Hrp2; ipureintro; exact hsr
            ihave Hru2 := reqPtrOwn_persist ru rr $$ Hru
            imod Hru2 with #Hru2
            ihave #Hru3 := Hru2
            iunfold reqPtrRO at Hru3
            icases Hru3 with ⟨%gr, #Hgr, #Hgrr⟩
            iStructNamed Hgr
            iunfold reqRO at Hgrr
            icases Hgrr with ⟨%Hgrv, #Hge⟩
            have hgT : sint.Z gr.Term' = rr.term := Hgrv.2.2.1
            have hgC : sint.Z gr.Commit' = rr.commit := Hgrv.2.2.2.2.2.2.2.1
            wpx
            wp_method_call
            try wp_auto
            wp_apply wp_tlg g.LedLog' s.ledLog gr.Term' ll $$ [HLedLog] as %u #Hu
            · iframe HLedLog; ipureintro; rw [hgT]; exact hll
            wpx
            wp_apply wp_sc p s u ll gr.Commit' gr.Term' b $$ [Hs Hu]
            · iframe Hs Hu; ipureintro; rw [hgC, hgT]; exact hsc
            wpx
            cases b
            · simp only [Bool.false_eq_true, ite_false] at hr
              cases hr
              wpx
              iapply HΦ
              ipureintro
              exact commitRecRel_zero
            · simp only [ite_true] at hr
              obtain ⟨k, hk, hr⟩ := bind_ok (m := s.idx n) hr
              wpx
              wp_apply wp_idx p s n k $$ [Hs] as %wk %Hwk
              · iframe Hs; ipureintro; exact hk
              obtain ⟨Hwk1, Hwk2⟩ := Hwk
              have Hk0 : 0 ≤ sint.Z wk := by omega
              have hkn : sint.nat wk = k := by have := sint_nat_cast Hk0; omega
              have Hk1 : sint.Z wk < s.cfg.server.length := by rw [Hwk1]; exact_mod_cast Hwk2
              wpx
              wp_apply wp_lr p s wk gr.Commit' r $$ [Hs] as %grr %Hgrr
              · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, by rw [hkn, hgC]; exact hr⟩
              wpx
              iapply HΦ
              ipureintro
              exact Hgrr
          · simp only [hov, ite_true] at hr
            cases hr
            wpx
            iapply HΦ
            ipureintro
            exact commitRecRel_zero
        · have hnsn := beq_of_ne' Hif
          simp only [hnsn, Bool.false_eq_true, ite_false] at hr
          simp (config := { decide := true }) at hr
          subst hr
          iapply HΦ
          ipureintro
          exact commitRecRel_zero
  · have hns := Hif
    simp only [beq_of_ne' hns, pure_ok, andM_ok_false, ok_bind, Bool.false_eq_true, ite_false] at hr
    wpx
    wp_if_destruct
    · first | exact absurd Hif hns | exact absurd rfl hns
    wpx
    wp_if_destruct
    · simp only [beq_self_eq_true, ite_true] at hr
      wpx
      wp_method_call
      try wp_auto
      wp_apply wp_has g.Ready' s.ready n $$ [HReady]
      · iexact HReady
      wpx
      cases hrd : s.ready.has n
      · simp only [hrd, Bool.not_false, orM_ok_true, ok_bind, ite_true] at hr
        cases hr
        wpx
        iapply HΦ; ipureintro; exact commitRecRel_zero
      simp only [hrd, Bool.not_true, orM_ok_false] at hr
      cases hkd : ev.kind_ with
      | error _ => simp [hkd, orM] at hr
      | ok kd =>
      simp only [hkd, ok_bind] at hr
      wpx
      wp_apply wp_kind e ev kd $$ [He]
      · iframe He; ipureintro; exact hkd
      wpx
      wp_if_destruct
      · simp only [beq_self_eq_true, orM_ok_true, ok_bind, ite_true] at hr
        cases hr
        wpx
        iapply HΦ; ipureintro; exact commitRecRel_zero
      have hntn := beq_of_ne' Hif
      simp only [hntn, orM_ok_false] at hr
      cases hcm : ev.commit_ with
      | error _ => simp [hcm] at hr
      | ok cm =>
      cases hk : s.idx n with
      | error _ => simp [hcm, hk] at hr
      | ok k =>
      simp only [hcm, hk, ok_bind] at hr
      wpx
      wp_apply wp_commit e ev cm $$ [He] as %wcm %Hwcm
      · iframe He; ipureintro; exact hcm
      wpx
      wp_apply wp_idx p s n k $$ [Hs] as %wk %Hwk
      · iframe Hs; ipureintro; exact hk
      obtain ⟨Hwk1, Hwk2⟩ := Hwk
      have Hk0 : 0 ≤ sint.Z wk := by omega
      have hkn : sint.nat wk = k := by have := sint_nat_cast Hk0; omega
      have Hk1 : sint.Z wk < s.cfg.server.length := by rw [Hwk1]; exact_mod_cast Hwk2
      icases intsRO_at g.CommitIndex' s.commitIndex wk (by rw [HWf.len_commitIndex]; exact ⟨Hk0, Hk1⟩) $$ HCommitIndex with ⟨%wci, #Hwci, %Hwciv⟩
      rw [← hkn] at hr
      wpx
      wp_apply wp_load_at g.CommitIndex' wk wci Hk0 $$ [Hwci]
      · iexact Hwci
      wpx
      wp_if_destruct
      · have hle : cm ≤ s.commitIndex[sint.nat wk]! := by rw [← Hwciv, ← Hwcm]; exact Hif
        simp only [decide_eq_true hle, ite_true] at hr
        cases hr
        wpx
        iapply HΦ; ipureintro; exact commitRecRel_zero
      have hle : ¬ cm ≤ s.commitIndex[sint.nat wk]! := by rw [← Hwciv, ← Hwcm]; exact Hif
      simp only [decide_eq_false hle, Bool.false_eq_true, ite_false] at hr
      wpx
      wp_apply wp_kind e ev kd $$ [He]
      · iframe He; ipureintro; exact hkd
      wpx
      wp_if_destruct
      · simp only [beq_self_eq_true, andM_ok_true] at hr
        cases hrs : ev.resp_ with
        | error _ => simp [hrs, andM] at hr
        | ok rs =>
        cases hsu : rs.success_ with
        | error _ => simp [hrs, hsu, andM] at hr
        | ok su =>
        simp only [hrs, hsu, ok_bind] at hr
        wp_apply wp_resp e ev rs $$ [He] as %rsp #Hrsp
        · iframe He; ipureintro; exact hrs
        wpx
        wp_apply wp_succ rsp rs su $$ [Hrsp]
        · iframe Hrsp; ipureintro; exact hsu
        wpx
        wp_if_destruct
        · try subst Hif
          simp only [andM_ok_false, ok_bind, Bool.false_eq_true, ite_false] at hr
          wpx
          wp_apply wp_kind e ev _ $$ [He]
          · iframe He; ipureintro; exact hkd
          wpx
          simp only [show (go!"append" == go!"snapshot") = false from by decide, andM_ok_false, ok_bind, Bool.false_eq_true, ite_false] at hr
          wp_apply wp_idx p s n k $$ [Hs] as %wk2 %Hwk2
          · iframe Hs; ipureintro; exact hk
          have hw2 : wk = wk2 := by rw [sint_eq_iff, Hwk2.1, Hwk1]
          subst hw2
          wpx
          wp_apply wp_commit e ev cm $$ [He] as %wcm2 %Hwcm2
          · iframe He; ipureintro; exact hcm
          wpx
          wp_apply wp_lr p s wk wcm2 r $$ [Hs] as %grr %Hgrr
          · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, by rw [Hwcm2]; exact hr⟩
          wpx
          iapply HΦ; ipureintro; exact Hgrr
        · try subst Hif
          simp only [andM_ok_true] at hr
          cases hrq : ev.req_ with
          | error _ => simp [hrq, andM] at hr
          | ok rq =>
          cases hc : rq.commit_ with
          | error _ => simp [hrq, hc, andM] at hr
          | ok c =>
          simp only [hrq, hc, ok_bind] at hr
          try wp_pures
          wp_apply wp_commit e ev cm $$ [He] as %wcm3 %Hwcm3
          · iframe He; ipureintro; exact hcm
          wpx
          wp_apply wp_req e ev rq $$ [He] as %rp #Hrp
          · iframe He; ipureintro; exact hrq
          wpx
          wp_apply wp_rc rp rq c $$ [Hrp] as %wc %Hwc
          · iframe Hrp; ipureintro; exact hc
          wpx
          wp_if_destruct
          · have hle2 : cm ≤ c := by rw [← Hwcm3, ← Hwc]; exact Hif
            simp only [decide_eq_true hle2, ite_true] at hr
            cases ht : rq.term_ with
            | error _ => simp [ht] at hr
            | ok t =>
            simp only [hrq, ht, ok_bind] at hr
            cases hr
            wpx
            wp_apply wp_commit e ev cm $$ [He] as %wcm4 %Hwcm4
            · iframe He; ipureintro; exact hcm
            wpx
            wp_apply wp_req e ev rq $$ [He] as %rp2 #Hrp2
            · iframe He; ipureintro; exact hrq
            wpx
            wp_apply wp_rt rp2 rq t $$ [Hrp2] as %wt %Hwt
            · iframe Hrp2; ipureintro; exact ht
            wpx
            iapply HΦ; ipureintro; exact ⟨Hwcm4, Hwt, rfl⟩
          · have hle2 : ¬ cm ≤ c := by rw [← Hwcm3, ← Hwc]; exact Hif
            simp only [decide_eq_false hle2, Bool.false_eq_true, ite_false] at hr
            wpx
            wp_apply wp_kind e ev _ $$ [He]
            · iframe He; ipureintro; exact hkd
            wpx
            simp only [show (go!"append" == go!"snapshot") = false from by decide, andM_ok_false, ok_bind, Bool.false_eq_true, ite_false] at hr
            wp_apply wp_idx p s n k $$ [Hs] as %wk2 %Hwk2
            · iframe Hs; ipureintro; exact hk
            have hw2 : wk = wk2 := by rw [sint_eq_iff, Hwk2.1, Hwk1]
            subst hw2
            wpx
            wp_apply wp_commit e ev cm $$ [He] as %wcm2 %Hwcm2
            · iframe He; ipureintro; exact hcm
            wpx
            wp_apply wp_lr p s wk wcm2 r $$ [Hs] as %grr %Hgrr
            · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, by rw [Hwcm2]; exact hr⟩
            wpx
            iapply HΦ; ipureintro; exact Hgrr
      · have hnap := beq_of_ne' Hif
        simp only [hnap, andM_ok_false, ok_bind, Bool.false_eq_true, ite_false] at hr
        wp_apply wp_kind e ev _ $$ [He]
        · iframe He; ipureintro; exact hkd
        wpx
        wp_if_destruct
        · simp only [beq_self_eq_true, andM_ok_true] at hr
          cases hrs : ev.resp_ with
          | error _ => simp [hrs, andM] at hr
          | ok rs =>
          cases hsu : rs.success_ with
          | error _ => simp [hrs, hsu, andM] at hr
          | ok su =>
          simp only [hrs, hsu, ok_bind] at hr
          wp_apply wp_resp e ev rs $$ [He] as %rsp #Hrsp
          · iframe He; ipureintro; exact hrs
          wpx
          wp_apply wp_succ rsp rs su $$ [Hrsp]
          · iframe Hrsp; ipureintro; exact hsu
          wpx
          wp_if_destruct
          · try subst Hif
            simp only [andM_ok_false, ok_bind, Bool.false_eq_true, ite_false] at hr
            wpx
            wp_apply wp_idx p s n k $$ [Hs] as %wk2 %Hwk2
            · iframe Hs; ipureintro; exact hk
            have hw2 : wk = wk2 := by rw [sint_eq_iff, Hwk2.1, Hwk1]
            subst hw2
            wpx
            wp_apply wp_commit e ev cm $$ [He] as %wcm2 %Hwcm2
            · iframe He; ipureintro; exact hcm
            wpx
            wp_apply wp_lr p s wk wcm2 r $$ [Hs] as %grr %Hgrr
            · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, by rw [Hwcm2]; exact hr⟩
            wpx
            iapply HΦ; ipureintro; exact Hgrr
          · try subst Hif
            simp only [andM_ok_true] at hr
            cases hrq : ev.req_ with
            | error _ => simp [hrq, andM] at hr
            | ok rq =>
            cases hc : rq.index_ with
            | error _ => simp [hrq, hc, andM] at hr
            | ok c =>
            simp only [hrq, hc, ok_bind] at hr
            try wp_pures
            wp_apply wp_commit e ev cm $$ [He] as %wcm3 %Hwcm3
            · iframe He; ipureintro; exact hcm
            wpx
            wp_apply wp_req e ev rq $$ [He] as %rp #Hrp
            · iframe He; ipureintro; exact hrq
            wpx
            wp_apply wp_ri rp rq c $$ [Hrp] as %wc %Hwc
            · iframe Hrp; ipureintro; exact hc
            wpx
            wp_if_destruct
            · have hle2 : cm ≤ c := by rw [← Hwcm3, ← Hwc]; exact Hif
              simp only [decide_eq_true hle2, ite_true] at hr
              cases ht : rq.term_ with
              | error _ => simp [ht] at hr
              | ok t =>
              simp only [hrq, ht, ok_bind] at hr
              cases hr
              wpx
              wp_apply wp_commit e ev cm $$ [He] as %wcm4 %Hwcm4
              · iframe He; ipureintro; exact hcm
              wpx
              wp_apply wp_req e ev rq $$ [He] as %rp2 #Hrp2
              · iframe He; ipureintro; exact hrq
              wpx
              wp_apply wp_rt rp2 rq t $$ [Hrp2] as %wt %Hwt
              · iframe Hrp2; ipureintro; exact ht
              wpx
              iapply HΦ; ipureintro; exact ⟨Hwcm4, Hwt, rfl⟩
            · have hle2 : ¬ cm ≤ c := by rw [← Hwcm3, ← Hwc]; exact Hif
              simp only [decide_eq_false hle2, Bool.false_eq_true, ite_false] at hr
              wpx
              wp_apply wp_idx p s n k $$ [Hs] as %wk2 %Hwk2
              · iframe Hs; ipureintro; exact hk
              have hw2 : wk = wk2 := by rw [sint_eq_iff, Hwk2.1, Hwk1]
              subst hw2
              wpx
              wp_apply wp_commit e ev cm $$ [He] as %wcm2 %Hwcm2
              · iframe He; ipureintro; exact hcm
              wpx
              wp_apply wp_lr p s wk wcm2 r $$ [Hs] as %grr %Hgrr
              · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, by rw [Hwcm2]; exact hr⟩
              wpx
              iapply HΦ; ipureintro; exact Hgrr
        · have hnsn := beq_of_ne' Hif
          simp only [hnsn, andM_ok_false, ok_bind, Bool.false_eq_true, ite_false] at hr
          wp_apply wp_idx p s n k $$ [Hs] as %wk2 %Hwk2
          · iframe Hs; ipureintro; exact hk
          have hw2 : wk = wk2 := by rw [sint_eq_iff, Hwk2.1, Hwk1]
          subst hw2
          wpx
          wp_apply wp_commit e ev cm $$ [He] as %wcm2 %Hwcm2
          · iframe He; ipureintro; exact hcm
          wpx
          wp_apply wp_lr p s wk wcm2 r $$ [Hs] as %grr %Hgrr
          · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, by rw [Hwcm2]; exact hr⟩
          wpx
          iapply HΦ; ipureintro; exact Hgrr
    · have hnr := Hif
      simp only [beq_of_ne' hnr, Bool.false_eq_true, ite_false] at hr
      wpx
      wp_if_destruct
      · simp only [beq_self_eq_true, pure_ok, andM_ok_true] at hr
        wpx
        wp_method_call
        try wp_auto
        wp_apply wp_has g.Ready' s.ready n $$ [HReady]
        · iexact HReady
        generalize hrd : s.ready.has n = rd at hr ⊢
        wpx
        wp_if_destruct
        rotate_left
        · try subst Hif
          simp only [andM_ok_true] at hr
          cases hk : s.idx n with
          | error _ => simp [hk] at hr
          | ok k =>
          cases hla : s.lateApply k ev with
          | error _ => simp [hk, hla] at hr
          | ok la =>
          simp only [hk, hla, ok_bind] at hr
          wp_apply wp_idx p s n k $$ [Hs] as %wk %Hwk
          · iframe Hs; ipureintro; exact hk
          obtain ⟨Hwk1, Hwk2⟩ := Hwk
          have Hk0 : 0 ≤ sint.Z wk := by omega
          have hkn : sint.nat wk = k := by have := sint_nat_cast Hk0; omega
          have Hk1 : sint.Z wk < s.cfg.server.length := by rw [Hwk1]; exact_mod_cast Hwk2
          wpx
          wp_apply wp_la p s wk e ev la $$ [Hs He]
          · iframe Hs He; ipureintro; exact ⟨Hk0, Hk1, by rw [hkn]; exact hla⟩
          wpx
          wp_if_destruct
          rotate_left
          · try subst Hif
            simp only [ite_true] at hr
            cases hr
            wpx
            iapply HΦ; ipureintro; exact commitRecRel_zero
          · try subst Hif
            simp only [Bool.false_eq_true, ite_false, show (go!"fsm.apply" != go!"snap.store") = true from by decide, Bool.true_or, orM_ok_true, andM_ok_true, ok_bind, ite_true] at hr
            wpx
            wp_apply wp_idx p s n k $$ [Hs] as %wq %Hwq
            · iframe Hs; ipureintro; exact hk
            obtain ⟨Hwq1, Hwq2⟩ := Hwq
            have Hq0 : 0 ≤ sint.Z wq := by omega
            have hqn : sint.nat wq = k := by have := sint_nat_cast Hq0; omega
            have Hq1 : sint.Z wq < s.cfg.server.length := by rw [Hwq1]; exact_mod_cast Hwq2
            rw [← hqn] at hr
            cases hcm : ev.commit_ with
            | error _ => simp [hcm] at hr
            | ok cm =>
            simp only [hcm, ok_bind] at hr
            wpx
            wp_apply wp_commit e ev cm $$ [He] as %wcm %Hwcm
            · iframe He; ipureintro; exact hcm
            icases intsRO_at g.CommitIndex' s.commitIndex wq (by rw [HWf.len_commitIndex]; exact ⟨Hq0, Hq1⟩) $$ HCommitIndex with ⟨%wci, #Hwci, %Hwciv⟩
            wpx
            wp_apply wp_load_at g.CommitIndex' wq wci Hq0 $$ [Hwci]
            · iexact Hwci
            wpx
            wp_if_destruct
            · have hle : cm ≤ s.commitIndex[sint.nat wq]! := by rw [← Hwciv, ← Hwcm]; exact Hif
              simp only [hle, ↓reduceIte] at hr
              cases hr
              wpx
              iapply HΦ; ipureintro; exact commitRecRel_zero
            have hle : ¬ cm ≤ s.commitIndex[sint.nat wq]! := by rw [← Hwciv, ← Hwcm]; exact Hif
            simp only [hle, ↓reduceIte] at hr
            cases haf : s.applyFollows (sint.nat wq) cm with
            | error _ => simp [haf] at hr
            | ok af =>
            simp only [haf, ok_bind] at hr
            wpx
            wp_apply wp_commit e ev cm $$ [He] as %wcm2 %Hwcm2
            · iframe He; ipureintro; exact hcm
            wpx
            wp_apply wp_af p s wq wcm2 af $$ [Hs]
            · iframe Hs; ipureintro; exact ⟨Hq0, Hq1, Hbd.cfg, by rw [Hwcm2]; exact haf⟩
            wpx
            wp_if_destruct
            rotate_left
            · try subst Hif
              simp only [ite_true] at hr
              icases pendingRO_at _ _ wq (by rw [HWf.len_pending]; exact ⟨Hq0, Hq1⟩) $$ HPending with ⟨%v, #Hv, #Hpv⟩
              irevert Hpv
              cases hpk : s.pending[sint.nat wq]! with
              | none => rw [hpk] at hr; obtain ⟨_, h, _⟩ := bind_ok hr; exact absurd h (evalError_ne_ok _ _)
              | some pm =>
              iintro #Hpv
              rw [hpk] at hr
              simp only [hcm, ok_bind] at hr
              cases hr
              iunfold factPtrRO at Hpv
              icases Hpv with ⟨%gm, #Hgm, #Hm⟩
              iunfold factRO at Hm
              icases Hm with ⟨%Hmf, #Hme⟩
              ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hgm
              wpx
              wp_apply wp_load_at g.Pending' wq v Hq0 $$ [Hv]
              · iexact Hv
              wpx
              wp_if_destruct
              · first | exact absurd Hif Hnn | exact absurd rfl Hnn
              wpx
              wp_apply wp_commit e ev cm $$ [He] as %wcm3 %Hwcm3
              · iframe He; ipureintro; exact hcm
              wpx
              wp_apply wp_load_at g.Pending' wq v Hq0 $$ [Hv]
              · iexact Hv
              iStructNamed Hgm
              wpx
              iapply HΦ; ipureintro; exact ⟨Hwcm3, Hmf.2.2.2.1, rfl⟩
            · try subst Hif
              simp only [Bool.false_eq_true, ite_false] at hr
              wpx
              wp_apply wp_commit e ev cm $$ [He] as %wcm4 %Hwcm4
              · iframe He; ipureintro; exact hcm
              wpx
              wp_apply wp_lr p s wq wcm4 r $$ [Hs] as %grr %Hgrr
              · iframe Hs; ipureintro; exact ⟨Hq0, Hq1, by rw [Hwcm4]; exact hr⟩
              wpx
              iapply HΦ; ipureintro; exact Hgrr
        · try subst Hif
          simp only [andM_ok_false, ok_bind, Bool.false_eq_true, ite_false, show (go!"fsm.apply" != go!"snap.store") = true from by decide, Bool.true_or, orM_ok_true, andM_ok_true, ite_true] at hr
          cases hk : s.idx n with
          | error _ => simp [hk] at hr
          | ok k =>
          simp only [hk, ok_bind] at hr
          wpx
          wp_apply wp_idx p s n k $$ [Hs] as %wq %Hwq
          · iframe Hs; ipureintro; exact hk
          obtain ⟨Hwq1, Hwq2⟩ := Hwq
          have Hq0 : 0 ≤ sint.Z wq := by omega
          have hqn : sint.nat wq = k := by have := sint_nat_cast Hq0; omega
          have Hq1 : sint.Z wq < s.cfg.server.length := by rw [Hwq1]; exact_mod_cast Hwq2
          rw [← hqn] at hr
          cases hcm : ev.commit_ with
          | error _ => simp [hcm] at hr
          | ok cm =>
          simp only [hcm, ok_bind] at hr
          wpx
          wp_apply wp_commit e ev cm $$ [He] as %wcm %Hwcm
          · iframe He; ipureintro; exact hcm
          icases intsRO_at g.CommitIndex' s.commitIndex wq (by rw [HWf.len_commitIndex]; exact ⟨Hq0, Hq1⟩) $$ HCommitIndex with ⟨%wci, #Hwci, %Hwciv⟩
          wpx
          wp_apply wp_load_at g.CommitIndex' wq wci Hq0 $$ [Hwci]
          · iexact Hwci
          wpx
          wp_if_destruct
          · have hle : cm ≤ s.commitIndex[sint.nat wq]! := by rw [← Hwciv, ← Hwcm]; exact Hif
            simp only [hle, ↓reduceIte] at hr
            cases hr
            wpx
            iapply HΦ; ipureintro; exact commitRecRel_zero
          have hle : ¬ cm ≤ s.commitIndex[sint.nat wq]! := by rw [← Hwciv, ← Hwcm]; exact Hif
          simp only [hle, ↓reduceIte] at hr
          cases haf : s.applyFollows (sint.nat wq) cm with
          | error _ => simp [haf] at hr
          | ok af =>
          simp only [haf, ok_bind] at hr
          wpx
          wp_apply wp_commit e ev cm $$ [He] as %wcm2 %Hwcm2
          · iframe He; ipureintro; exact hcm
          wpx
          wp_apply wp_af p s wq wcm2 af $$ [Hs]
          · iframe Hs; ipureintro; exact ⟨Hq0, Hq1, Hbd.cfg, by rw [Hwcm2]; exact haf⟩
          wpx
          wp_if_destruct
          rotate_left
          · try subst Hif
            simp only [ite_true] at hr
            icases pendingRO_at _ _ wq (by rw [HWf.len_pending]; exact ⟨Hq0, Hq1⟩) $$ HPending with ⟨%v, #Hv, #Hpv⟩
            irevert Hpv
            cases hpk : s.pending[sint.nat wq]! with
            | none => rw [hpk] at hr; obtain ⟨_, h, _⟩ := bind_ok hr; exact absurd h (evalError_ne_ok _ _)
            | some pm =>
            iintro #Hpv
            rw [hpk] at hr
            simp only [hcm, ok_bind] at hr
            cases hr
            iunfold factPtrRO at Hpv
            icases Hpv with ⟨%gm, #Hgm, #Hm⟩
            iunfold factRO at Hm
            icases Hm with ⟨%Hmf, #Hme⟩
            ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hgm
            wpx
            wp_apply wp_load_at g.Pending' wq v Hq0 $$ [Hv]
            · iexact Hv
            wpx
            wp_if_destruct
            · first | exact absurd Hif Hnn | exact absurd rfl Hnn
            wpx
            wp_apply wp_commit e ev cm $$ [He] as %wcm3 %Hwcm3
            · iframe He; ipureintro; exact hcm
            wpx
            wp_apply wp_load_at g.Pending' wq v Hq0 $$ [Hv]
            · iexact Hv
            iStructNamed Hgm
            wpx
            iapply HΦ; ipureintro; exact ⟨Hwcm3, Hmf.2.2.2.1, rfl⟩
          · try subst Hif
            simp only [Bool.false_eq_true, ite_false] at hr
            wpx
            wp_apply wp_commit e ev cm $$ [He] as %wcm4 %Hwcm4
            · iframe He; ipureintro; exact hcm
            wpx
            wp_apply wp_lr p s wq wcm4 r $$ [Hs] as %grr %Hgrr
            · iframe Hs; ipureintro; exact ⟨Hq0, Hq1, by rw [Hwcm4]; exact hr⟩
            wpx
            iapply HΦ; ipureintro; exact Hgrr
      · have hnf := Hif
        simp only [beq_of_ne' hnf, pure_ok, andM_ok_false, ok_bind, Bool.false_eq_true, ite_false, Bool.false_or] at hr
        wpx
        wp_if_destruct
        · first | exact absurd Hif hnf | exact absurd rfl hnf
        wp_if_destruct
        · simp only [beq_self_eq_true, andM_ok_true, show (go!"snap.store" != go!"snap.store") = false from by decide, orM_ok_false] at hr
          cases hkd : ev.kind_ with
          | error _ => simp [hkd] at hr
          | ok kd =>
          simp only [hkd, ok_bind] at hr
          wpx
          wp_apply wp_kind e ev kd $$ [He]
          · iframe He; ipureintro; exact hkd
          wpx
          wp_if_destruct
          · simp only [beq_self_eq_true, ite_true] at hr
            cases hk : s.idx n with
            | error _ => simp [hk] at hr
            | ok k =>
            simp only [hk, ok_bind] at hr
            wpx
            wp_apply wp_idx p s n k $$ [Hs] as %wq %Hwq
            · iframe Hs; ipureintro; exact hk
            obtain ⟨Hwq1, Hwq2⟩ := Hwq
            have Hq0 : 0 ≤ sint.Z wq := by omega
            have hqn : sint.nat wq = k := by have := sint_nat_cast Hq0; omega
            have Hq1 : sint.Z wq < s.cfg.server.length := by rw [Hwq1]; exact_mod_cast Hwq2
            rw [← hqn] at hr
            cases hcm : ev.commit_ with
            | error _ => simp [hcm] at hr
            | ok cm =>
            simp only [hcm, ok_bind] at hr
            wpx
            wp_apply wp_commit e ev cm $$ [He] as %wcm %Hwcm
            · iframe He; ipureintro; exact hcm
            icases intsRO_at g.CommitIndex' s.commitIndex wq (by rw [HWf.len_commitIndex]; exact ⟨Hq0, Hq1⟩) $$ HCommitIndex with ⟨%wci, #Hwci, %Hwciv⟩
            wpx
            wp_apply wp_load_at g.CommitIndex' wq wci Hq0 $$ [Hwci]
            · iexact Hwci
            wpx
            wp_if_destruct
            · have hle : cm ≤ s.commitIndex[sint.nat wq]! := by rw [← Hwciv, ← Hwcm]; exact Hif
              simp only [hle, ↓reduceIte] at hr
              cases hr
              wpx
              iapply HΦ; ipureintro; exact commitRecRel_zero
            have hle : ¬ cm ≤ s.commitIndex[sint.nat wq]! := by rw [← Hwciv, ← Hwcm]; exact Hif
            simp only [hle, ↓reduceIte] at hr
            cases haf : s.applyFollows (sint.nat wq) cm with
            | error _ => simp [haf] at hr
            | ok af =>
            simp only [haf, ok_bind] at hr
            wpx
            wp_apply wp_commit e ev cm $$ [He] as %wcm2 %Hwcm2
            · iframe He; ipureintro; exact hcm
            wpx
            wp_apply wp_af p s wq wcm2 af $$ [Hs]
            · iframe Hs; ipureintro; exact ⟨Hq0, Hq1, Hbd.cfg, by rw [Hwcm2]; exact haf⟩
            wpx
            wp_if_destruct
            rotate_left
            · try subst Hif
              simp only [ite_true] at hr
              icases pendingRO_at _ _ wq (by rw [HWf.len_pending]; exact ⟨Hq0, Hq1⟩) $$ HPending with ⟨%v, #Hv, #Hpv⟩
              irevert Hpv
              cases hpk : s.pending[sint.nat wq]! with
              | none => rw [hpk] at hr; obtain ⟨_, h, _⟩ := bind_ok hr; exact absurd h (evalError_ne_ok _ _)
              | some pm =>
              iintro #Hpv
              rw [hpk] at hr
              simp only [hcm, ok_bind] at hr
              cases hr
              iunfold factPtrRO at Hpv
              icases Hpv with ⟨%gm, #Hgm, #Hm⟩
              iunfold factRO at Hm
              icases Hm with ⟨%Hmf, #Hme⟩
              ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hgm
              wpx
              wp_apply wp_load_at g.Pending' wq v Hq0 $$ [Hv]
              · iexact Hv
              wpx
              wp_if_destruct
              · first | exact absurd Hif Hnn | exact absurd rfl Hnn
              wpx
              wp_apply wp_commit e ev cm $$ [He] as %wcm3 %Hwcm3
              · iframe He; ipureintro; exact hcm
              wpx
              wp_apply wp_load_at g.Pending' wq v Hq0 $$ [Hv]
              · iexact Hv
              iStructNamed Hgm
              wpx
              iapply HΦ; ipureintro; exact ⟨Hwcm3, Hmf.2.2.2.1, rfl⟩
            · try subst Hif
              simp only [Bool.false_eq_true, ite_false] at hr
              wpx
              wp_apply wp_commit e ev cm $$ [He] as %wcm4 %Hwcm4
              · iframe He; ipureintro; exact hcm
              wpx
              wp_apply wp_lr p s wq wcm4 r $$ [Hs] as %grr %Hgrr
              · iframe Hs; ipureintro; exact ⟨Hq0, Hq1, by rw [Hwcm4]; exact hr⟩
              wpx
              iapply HΦ; ipureintro; exact Hgrr
          · simp only [beq_of_ne' Hif, Bool.false_eq_true, ite_false] at hr
            cases hr
            wpx
            iapply HΦ; ipureintro; exact commitRecRel_zero
        · simp only [beq_of_ne' Hif, andM_ok_false, ok_bind, Bool.false_eq_true, ite_false] at hr
          cases hr
          wpx
          iapply HΦ; ipureintro; exact commitRecRel_zero

end proof

end HraftCheck
end EtcdGrove
end Perennial

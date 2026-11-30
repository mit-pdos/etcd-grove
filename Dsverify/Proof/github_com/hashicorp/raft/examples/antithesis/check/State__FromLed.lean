/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.FromLed`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__FromLed
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__term
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.leadersHas
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.TermLogs__Has
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__peer
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.TermLogs__Get
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__prevLogIndex
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__entries
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__prevLogTerm
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.TermAt
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.SubSeq
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.EntriesEqual
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__commit
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SendCommits
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LedCommit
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
theorem State.FromLed.wp_proof
    (wp_term : Req.term.spec (GF := GF) (hG := hG))
    (wp_lh : leadersHas.spec (GF := GF) (hG := hG))
    (wp_has : TermLogs.Has.spec (GF := GF) (hG := hG))
    (wp_peer : Event.peer.spec (GF := GF) (hG := hG))
    (wp_get : TermLogs.Get.spec (GF := GF) (hG := hG))
    (wp_pli : Req.prevLogIndex.spec (GF := GF) (hG := hG))
    (wp_es : Req.entries.spec (GF := GF) (hG := hG))
    (wp_plt : Req.prevLogTerm.spec (GF := GF) (hG := hG))
    (wp_ta : TermAt.spec (GF := GF) (hG := hG))
    (wp_ss : SubSeq.spec (GF := GF) (hG := hG))
    (wp_ee : EntriesEqual.spec (GF := GF) (hG := hG))
    (wp_c : Req.commit.spec (GF := GF) (hG := hG))
    (wp_sc : State.SendCommits.spec (GF := GF) (hG := hG))
    (wp_idx : State.idx.spec (GF := GF) (hG := hG))
    (wp_lc : State.LedCommit.spec (GF := GF) (hG := hG))
    (wp_at : At.spec (GF := GF) (hG := hG)) :
    State.FromLed.spec (GF := GF) (hG := hG) := by
  intro p s n e ev rp r b
  wp_start as ⟨#Hs, #He, #Hr, %Hpre⟩
  obtain ⟨Hbd, Hpl, Hel, Hb⟩ := Hpre
  obtain ⟨bb, hbb, hW⟩ := Hbd
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.fromLed at Hb
  obtain ⟨t, ht, Hb⟩ := bind_ok (m := r.term_) Hb
  have hcb : (s.cfg.server.length : Int) < numBound := hW.cfg
  wpx
  wp_apply wp_term rp r t $$ [Hr] as %wt %Hwt
  · iframe Hr; ipureintro; exact ht
  wpx
  wp_apply wp_lh g.Leaders' s.leaders _ { server := n, term := t } $$ [HLeaders]
  · iframe HLeaders; ipureintro; exact ⟨rfl, Hwt⟩
  wpx
  cases h1 : leadersHas s.leaders { server := n, term := t }
  · rw [h1] at Hb; simp only [Bool.not_false, if_true] at Hb; cases Hb
    wpx; iapply HΦ; iempintro
  rw [h1] at Hb; simp only [Bool.not_true, Bool.false_eq_true, if_false] at Hb
  wpx
  wp_method_call
  try wp_auto
  wp_apply wp_has g.LedLog' s.ledLog wt $$ [HLedLog]
  · iexact HLedLog
  rw [Hwt]
  wpx
  cases h2 : s.ledLog.has t
  · rw [h2] at Hb; simp only [Bool.not_false, if_true] at Hb; cases Hb
    wpx; iapply HΦ; iempintro
  rw [h2] at Hb; simp only [Bool.not_true, Bool.false_eq_true, if_false] at Hb
  obtain ⟨pe, hpe, Hb⟩ := bind_ok (m := ev.peer_) Hb
  wpx
  wp_apply wp_peer e ev pe $$ [He]
  · iframe He; ipureintro; exact hpe
  wpx
  by_cases hpn : pe = n
  · rw [decide_eq_true hpn]
    rw [if_pos (by simp [hpn])] at Hb; cases Hb
    wpx; iapply HΦ; iempintro
  rw [decide_eq_false hpn]
  rw [if_neg (by simp [hpn])] at Hb
  obtain ⟨l, hl, Hb⟩ := bind_ok (m := s.ledLog.get t) Hb
  wpx
  wp_method_call
  try wp_auto
  wp_apply wp_get g.LedLog' s.ledLog wt l $$ [HLedLog] as %ll #Hll
  · iframe HLedLog; ipureintro; rw [Hwt]; exact hl
  ihave %Hlen := logRO_len ll l $$ Hll
  obtain ⟨pp, hpp, Hb⟩ := bind_ok (m := r.prevLogIndex_) Hb
  obtain ⟨es, hes, Hb⟩ := bind_ok (m := r.entries_) Hb
  have hpp' : pp = r.prevLogIndex := (need_pure_ok hpp).2
  have hes' : es = r.entries := (need_pure_ok hes).2
  subst hpp' hes'
  have hN := numBound_eq
  unfold numOk at Hpl
  wpx
  wp_apply wp_pli rp r _ $$ [Hr] as %wp %Hwp
  · iframe Hr; ipureintro; exact hpp
  wpx
  wp_apply wp_es rp r _ $$ [Hr] as %el #Hel'
  · iframe Hr; ipureintro; exact hes
  ihave %Hell := logRO_len el _ $$ Hel'
  wpx
  have hsum : sint.Z (wp + el.len) = r.prevLogIndex + r.entries.length :=
    by rw [sint_add (by omega) (by omega), Hwp, Hell]
  by_cases hc1 : r.prevLogIndex + (r.entries.length : Int) ≤ l.length
  · rw [decide_eq_true (show sint.Z (wp + el.len) ≤ sint.Z ll.len by rw [hsum, Hlen]; exact hc1)]
    rw [if_neg (by simp [hc1])] at Hb
    obtain ⟨pt, hpt, Hb⟩ := bind_ok (m := r.prevLogTerm_) Hb
    wpx
    wp_apply wp_plt rp r pt $$ [Hr] as %wpt %Hwpt
    · iframe Hr; ipureintro; exact hpt
    wpx
    wp_apply wp_ta ll l wp $$ [Hll] as %wta %Hwta
    · iexact Hll
    wpx
    by_cases hc2 : pt = termAt l r.prevLogIndex
    · rw [decide_eq_true (show wpt = wta by rw [sint_eq_iff, Hwpt, Hwta, Hwp]; exact hc2)]
      rw [if_neg (by simp [hc2])] at Hb
      obtain ⟨e1, he1, Hb⟩ := bind_ok (m := r.entries_) Hb
      obtain ⟨e2, he2, Hb⟩ := bind_ok (m := r.entries_) Hb
      rw [hes] at he1 he2; cases he1; cases he2
      obtain ⟨sb, hsb, Hb⟩ := bind_ok (m := subSeq l _ _) Hb
      wpx
      wp_apply wp_es rp r _ $$ [Hr] as %el1 #Hel1
      · iframe Hr; ipureintro; exact hes
      wpx
      wp_apply wp_es rp r _ $$ [Hr] as %el2 #Hel2
      · iframe Hr; ipureintro; exact hes
      ihave %Hell2 := logRO_len el2 _ $$ Hel2
      wpx
      have hp1 : sint.Z (wp + W64 1) = r.prevLogIndex + 1 := by
        rw [sint_add (by rw [sint_one]; omega) (by rw [sint_one]; omega), Hwp, sint_one]
      have hsum2 : sint.Z (wp + el2.len) = r.prevLogIndex + r.entries.length :=
        by rw [sint_add (by omega) (by omega), Hwp, Hell2]
      wp_apply wp_ss ll l (wp + W64 1) (wp + el2.len) sb $$ [Hll] as %sl #Hsl
      · iframe Hll; ipureintro; rw [hp1, hsum2]; exact hsb
      wpx
      wp_apply wp_ee el1 _ sl sb $$ [Hel1 Hsl]
      · iframe Hel1 Hsl
      wpx
      cases h3 : entriesEqual r.entries sb
      · rw [h3] at Hb; simp only [Bool.not_false, if_true] at Hb; cases Hb
        wpx; iapply HΦ; iempintro
      rw [h3] at Hb; simp only [Bool.not_true, Bool.false_eq_true, if_false] at Hb
      obtain ⟨c, hc, Hb⟩ := bind_ok (m := r.commit_) Hb
      obtain ⟨sc, hsc, Hb⟩ := bind_ok (m := s.sendCommits l c t) Hb
      wpx
      wp_apply wp_c rp r c $$ [Hr] as %wc %Hwc
      · iframe Hr; ipureintro; exact hc
      wpx
      wp_apply wp_sc p s ll l wc wt sc $$ [Hs Hll]
      · iframe Hs Hll; ipureintro; rw [Hwc, Hwt]; exact hsc
      wpx
      cases sc
      · simp only [Bool.false_eq_true, if_false] at Hb; cases Hb
        wpx; iapply HΦ; iempintro
      simp only [if_true] at Hb
      obtain ⟨k, hk, Hb⟩ := bind_ok (m := s.idx n) Hb
      obtain ⟨lc, hlc, Hb⟩ := bind_ok (m := s.ledCommit k c) Hb
      wpx
      wp_apply wp_idx p s n k $$ [Hs] as %wk %Hwk
      · iframe Hs; ipureintro; exact hk
      obtain ⟨Hwk1, Hwk2⟩ := Hwk
      have Hk0 : 0 ≤ sint.Z wk := by omega
      have hkn : sint.nat wk = k := by have := sint_nat_cast Hk0; omega
      have Hk1 : sint.Z wk < s.cfg.server.length := by rw [Hwk1]; exact_mod_cast Hwk2
      wpx
      wp_apply wp_lc p s wk wc lc $$ [Hs]
      · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, hcb, by rw [hkn, Hwc]; exact hlc⟩
      wpx
      cases lc
      · simp only [Bool.not_false, if_true] at Hb; cases Hb
        wpx; iapply HΦ; iempintro
      simp only [Bool.not_true, Bool.false_eq_true, if_false] at Hb
      obtain ⟨en, hen, Hb⟩ := bind_ok (m := atE _ c) Hb
      icases logsRO_at _ _ wk (by rw [HWf.len_log]; exact ⟨Hk0, Hk1⟩) $$ HLog with ⟨%lv, #Hlv, #Hlk⟩
      rw [← hkn] at hen Hb
      wpx
      wp_apply wp_load_at g.Log' wk lv Hk0 $$ [Hlv]
      · iexact Hlv
      wpx
      wp_apply wp_at lv _ wc en $$ [Hlk] as %ge %Hge
      · iframe Hlk; ipureintro; rw [Hwc]; exact hen
      wpx
      by_cases hc4 : en.term ≤ t
      · rw [decide_eq_true (show sint.Z ge.Term' ≤ sint.Z wt by rw [Hge.1, Hwt]; exact hc4)]
        rw [if_neg (by simp [hc4])] at Hb
        obtain ⟨y, hy, Hb⟩ := bind_ok (m := andM _ _) Hb
        obtain ⟨x5, hx5, h51, h52⟩ := andM_ok hy
        cases hx5
        wpx
        by_cases hc5 : c ≤ (l.length : Int)
        · rw [show decide (sint.Z wc ≤ sint.Z ll.len) = true from by rw [Hwc, Hlen]; simpa using hc5]
          have h51 := h51 (by simpa using hc5)
          obtain ⟨s1, hs1, h51⟩ := bind_ok h51
          obtain ⟨s2, hs2, h51⟩ := bind_ok h51
          cases h51
          wpx
          wp_apply wp_load_at g.Log' wk lv Hk0 $$ [Hlv]
          · iexact Hlv
          wpx
          wp_apply wp_ss lv _ (W64 1) wc s1 $$ [Hlk] as %sl1 #Hsl1
          · iframe Hlk; ipureintro; rw [Hwc]; exact hs1
          wpx
          wp_apply wp_ss ll l (W64 1) wc s2 $$ [Hll] as %sl2 #Hsl2
          · iframe Hll; ipureintro; rw [Hwc]; exact hs2
          wpx
          wp_apply wp_ee sl1 s1 sl2 s2 $$ [Hsl1 Hsl2]
          · iframe Hsl1 Hsl2
          wpx
          cases hq : entriesEqual s1 s2
          · rw [hq] at Hb; simp only [Bool.not_false, if_true] at Hb; cases Hb
            wpx; iapply HΦ; iempintro
          · rw [hq] at Hb; simp only [Bool.not_true, Bool.false_eq_true, if_false] at Hb; cases Hb
            wpx; iapply HΦ; iempintro
        · rw [show decide (sint.Z wc ≤ sint.Z ll.len) = false from by rw [Hwc, Hlen]; simpa using hc5]
          rw [h52 (by simpa using hc5)] at Hb
          simp only [Bool.not_false, if_true] at Hb; cases Hb
          wpx; iapply HΦ; iempintro
      · rw [decide_eq_false (show ¬ sint.Z ge.Term' ≤ sint.Z wt by rw [Hge.1, Hwt]; exact hc4)]
        rw [if_pos (by simp [hc4])] at Hb; cases Hb
        wpx; iapply HΦ; iempintro
    · rw [decide_eq_false (show wpt ≠ wta by rw [Ne, sint_eq_iff, Hwpt, Hwta, Hwp]; exact hc2)]
      rw [if_pos (by simpa using hc2)] at Hb; cases Hb
      wpx; iapply HΦ; iempintro
  · rw [decide_eq_false (show ¬ sint.Z (wp + el.len) ≤ sint.Z ll.len by rw [hsum, Hlen]; exact hc1)]
    rw [if_pos (by simp [hc1])] at Hb; cases Hb
    wpx; iapply HΦ; iempintro

end proof

end HraftCheck
end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.DeleteSuffix`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__DeleteSuffix
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsHas
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__name
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__PrevOk
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__HasFirst
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.At
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.SubSeq
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setLog
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setConfirmed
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

theorem State.DeleteSuffix.wp_proof
    (wp_factsHas : factsHas.spec (GF := GF) (hG := hG))
    (wp_name : State.name.spec (GF := GF) (hG := hG))
    (wp_PrevOk : State.PrevOk.spec (GF := GF) (hG := hG))
    (wp_HasFirst : State.HasFirst.spec (GF := GF) (hG := hG))
    (wp_At : At.spec (GF := GF) (hG := hG))
    (wp_SubSeq : SubSeq.spec (GF := GF) (hG := hG))
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_setLog : setLog.spec (GF := GF) (hG := hG))
    (wp_setConfirmed : setConfirmed.spec (GF := GF) (hG := hG)) :
    State.DeleteSuffix.spec (GF := GF) (hG := hG) := by
  intro p s k gm m q o
  wp_start as ⟨#Hs, #Hm, %Hk⟩
  obtain ⟨hk0, hkn, hB, hpli, hml, hq, Ho⟩ := Hk
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  have hkN : sint.nat k < s.cfg.server.length := by word
  have hk' : ¬ sint.Z k < 0 := by omega
  have hk : ((sint.nat k : Nat) : Int) = sint.Z k := by word
  ihave #Hm0 := Hm
  iunfold factRO at Hm0
  icases Hm0 with ⟨%Hmr, #Hme⟩
  ihave %Hmel := logRO_len gm.Entries' m.entries $$ Hme
  have hmpl : sint.Z gm.PrevLogIndex' = m.prevLogIndex := Hmr.2.2.2.2.2.2.1
  have hmt : sint.Z gm.Term' = m.term := Hmr.2.2.2.1
  unfold State.deleteSuffix at Ho
  unfold bigOk at hpli hq
  have hml' : (m.entries.length : Int) < 2 ^ 61 := by rw [← numBound_eq]; exact hml
  have hpq : sint.Z (gm.PrevLogIndex' + q) = m.prevLogIndex + sint.Z q := by
    rw [sint_add (by omega) (by omega), hmpl]
  have hpq1 : sint.Z (gm.PrevLogIndex' + q - W64 1) = m.prevLogIndex + sint.Z q - 1 := by
    rw [sint_sub (by rw [hpq, sint_one]; omega) (by rw [hpq, sint_one]; omega), hpq, sint_one]
  have hq1 : sint.Z (q - W64 1) = sint.Z q - 1 := by rw [sint_sub_one (by omega)]
  icases intsRO_at g.CurrentTerm' s.currentTerm k (by rw [HWf.len_currentTerm]; exact ⟨hk0, hkn⟩) $$ HCurrentTerm with ⟨%w, #Hw, %Hwv⟩
  icases logsRO_at g.Log' s.log k (by rw [HWf.len_log]; exact ⟨hk0, hkn⟩) $$ HLog with ⟨%v, #Hv, #Hvl⟩
  ihave %Hvlen := logRO_len v _ $$ Hvl
  have hll := hB.log_len HWf hkN
  try wp_auto
  wp_apply wp_factsHas g.Msgs' s.msgs gm m $$ [HMsgs Hm]
  · iframe HMsgs Hm
  cases hfh : factsHas s.msgs m
  · simp only [hfh, Bool.false_and, Bool.not_false, ↓reduceIte] at Ho
    cases Ho
    try wp_auto
    iapply HΦ
    simp only [succOwn]; ipureintro; trivial
  try wp_auto
  wp_if_destruct
  rotate_left
  · have hty : (m.type == go!"append") = false := by rw [← Hmr.1]; simpa using Hif
    simp only [hfh, hty, Bool.true_and, Bool.false_and, Bool.not_false, ↓reduceIte] at Ho
    cases Ho
    try wp_auto
    iapply HΦ
    simp only [succOwn]; ipureintro; trivial
  have hty : (m.type == go!"append") = true := by rw [← Hmr.1]; simpa using Hif
  try wp_auto
  wp_apply wp_name p s k $$ [Hs]
  · iframe Hs; ipureintro; exact ⟨hk0, hkn⟩
  try wp_auto
  wp_if_destruct
  rotate_left
  · have hd : (m.dst == s.name (sint.nat k)) = false := by rw [← Hmr.2.2.1]; simpa using Hif
    simp only [hfh, hty, hd, Bool.true_and, Bool.and_false, Bool.not_false, ↓reduceIte] at Ho
    cases Ho
    try wp_auto
    iapply HΦ
    simp only [succOwn]; ipureintro; trivial
  have hd : (m.dst == s.name (sint.nat k)) = true := by rw [← Hmr.2.2.1]; simpa using Hif
  simp only [hfh, hty, hd, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at Ho
  try wp_auto
  wp_apply wp_load_at g.CurrentTerm' k w hk0 $$ [Hw]
  · iexact Hw
  try iintro -
  try wp_auto
  wp_if_destruct
  rotate_left
  · have ht : (m.term != s.currentTerm[sint.nat k]!) = true := by
      rw [bne_iff_ne, ← hmt, ← Hwv]; intro h; apply Hif; exact (sint_eq_iff _ _).2 h
    simp only [ht, ↓reduceIte] at Ho
    cases Ho
    try wp_auto
    iapply HΦ
    simp only [succOwn]; ipureintro; trivial
  have ht : (m.term != s.currentTerm[sint.nat k]!) = false := by
    rw [bne_eq_false_iff_eq, ← hmt, ← Hwv]
  simp only [ht, Bool.false_eq_true, ↓reduceIte] at Ho
  obtain ⟨b1, hb1, Ho⟩ := bind_ok Ho
  try wp_auto
  wp_apply wp_PrevOk p s k gm m b1 $$ [Hs Hm]
  · iframe Hs Hm; ipureintro; exact ⟨hk0, hkn, hb1⟩
  cases b1
  · simp only [Bool.not_false, ↓reduceIte] at Ho
    cases Ho
    try wp_auto
    iapply HΦ
    simp only [succOwn]; ipureintro; trivial
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at Ho
  try wp_auto
  wp_if_destruct
  rotate_left
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (nd_true (show ¬ (1 ≤ sint.Z q ∧ sint.Z q ≤ m.entries.length) by have h1 := sint_one; omega)))] at Ho
    cases Ho
    try wp_auto
    iapply HΦ
    simp only [succOwn]; ipureintro; trivial
  try wp_auto
  wp_if_destruct
  rotate_left
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (nd_true (show ¬ (1 ≤ sint.Z q ∧ sint.Z q ≤ m.entries.length) by omega)))] at Ho
    cases Ho
    try wp_auto
    iapply HΦ
    simp only [succOwn]; ipureintro; trivial
  rw [ite_eq_right_of_eq_false _ _ (eq_false (nd_false (show (1 ≤ sint.Z q ∧ sint.Z q ≤ m.entries.length) by have h1 := sint_one; omega)))] at Ho
  obtain ⟨b2, hb2, Ho⟩ := bind_ok Ho
  try wp_auto
  wp_apply wp_HasFirst p s k gm m (q - W64 1) b2 $$ [Hs Hm]
  · iframe Hs Hm; ipureintro
    refine ⟨hk0, hkn, hpli, by unfold bigOk; rw [hq1]; have h1 := sint_one; omega, by rw [hq1]; exact hb2⟩
  cases b2
  · simp only [Bool.not_false, ↓reduceIte] at Ho
    cases Ho
    try wp_auto
    iapply HΦ
    simp only [succOwn]; ipureintro; trivial
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at Ho
  try wp_auto
  wp_apply wp_load_at g.Log' k v hk0 $$ [Hv]
  · iexact Hv
  try iintro -
  try wp_auto
  wp_if_destruct
  rotate_left
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (nd_true (show ¬ (m.prevLogIndex + sint.Z q ≤ (s.log[sint.nat k]!).length) by rw [← hpq, ← Hvlen]; exact Hif)))] at Ho
    cases Ho
    try wp_auto
    iapply HΦ
    simp only [succOwn]; ipureintro; trivial
  rw [ite_eq_right_of_eq_false _ _ (eq_false (nd_false (show (m.prevLogIndex + sint.Z q ≤ (s.log[sint.nat k]!).length) by rw [← hpq, ← Hvlen]; exact Hif)))] at Ho
  obtain ⟨e1, he1, Ho⟩ := bind_ok Ho
  obtain ⟨e2, he2, Ho⟩ := bind_ok Ho
  try wp_auto
  wp_apply wp_load_at g.Log' k v hk0 $$ [Hv]
  · iexact Hv
  try iintro -
  try wp_auto
  wp_apply wp_At v _ (gm.PrevLogIndex' + q) e1 $$ [Hvl] as %g1 %Hg1
  · iframe Hvl; ipureintro; rw [hpq]; exact he1
  try wp_auto
  wp_apply wp_At gm.Entries' m.entries q e2 $$ [Hme] as %g2 %Hg2
  · iframe Hme; ipureintro; exact he2
  try wp_auto
  wp_if_destruct
  · have he : (e1.term == e2.term) = true := by rw [beq_iff_eq, ← Hg1.1, ← Hg2.1, Hif]
    simp only [he, ↓reduceIte] at Ho
    cases Ho
    try wp_auto
    iapply HΦ
    simp only [succOwn]; ipureintro; trivial
  have he : (e1.term == e2.term) = false := by
    rw [beq_eq_false_iff_ne, ← Hg1.1, ← Hg2.1]; intro h; apply Hif; exact (sint_eq_iff _ _).2 h
  simp only [he, Bool.false_eq_true, ↓reduceIte] at Ho
  icases logsRO_at g.Snap' s.snap k (by rw [HWf.len_snap]; exact ⟨hk0, hkn⟩) $$ HSnap with ⟨%v2, #Hv2, #Hvl2⟩
  ihave %Hvlen2 := logRO_len v2 _ $$ Hvl2
  try wp_auto
  wp_apply wp_load_at g.Snap' k v2 hk0 $$ [Hv2]
  · iexact Hv2
  try iintro -
  try wp_auto
  wp_if_destruct
  rotate_left
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (nd_true (show ¬ (m.prevLogIndex + sint.Z q > (s.snap[sint.nat k]!).length) by rw [← hpq, ← Hvlen2]; omega)))] at Ho
    cases Ho
    try wp_auto
    iapply HΦ
    simp only [succOwn]; ipureintro; trivial
  rw [ite_eq_right_of_eq_false _ _ (eq_false (nd_false (show (m.prevLogIndex + sint.Z q > (s.snap[sint.nat k]!).length) by rw [← hpq, ← Hvlen2]; omega)))] at Ho
  obtain ⟨l, hl, Ho⟩ := bind_ok Ho
  cases Ho
  try wp_auto
  wp_apply wp_clone p s $$ [Hs] as %qq Hq
  · iexact Hs
  try wp_auto
  wp_apply wp_load_at g.Log' k v hk0 $$ [Hv]
  · iexact Hv
  try iintro -
  try wp_auto
  wp_apply wp_SubSeq v _ (W64 1) (gm.PrevLogIndex' + q - W64 1) l $$ [Hvl] as %u0 #Hu0
  · iframe Hvl; ipureintro; rw [hpq1, sint_one]; exact hl
  try wp_auto
  wp_apply wp_setLog g.Log' s.log k u0 l $$ [HLog Hu0] as %u1 #Hu1
  · iframe HLog Hu0; ipureintro; rw [HWf.len_log]; exact hkn
  try wp_auto
  wp_apply wp_set_log qq s u1 (setLog s.log (sint.Z k) l) (by unfold setLog; rw [setAt_length, HWf.len_log]) $$ [Hq Hu1] as Hq
  · iframe Hq Hu1
  try wp_auto
  wp_apply wp_setConfirmed g.Confirmed' s.confirmed k _ ({ term := m.term, index := m.prevLogIndex + sint.Z q - 1 } : Confirmed) $$ [HConfirmed] as %u2 #Hu2
  · iframe HConfirmed
    isplitr
    · ipureintro; exact ⟨hmt, hpq1⟩
    ipureintro; rw [HWf.len_confirmed]; exact hkn
  try wp_auto
  wp_apply wp_set_confirmed qq ({ s with log := setLog s.log (sint.Z k) l }) u2 (setConfirmed s.confirmed (sint.Z k) { term := m.term, index := m.prevLogIndex + sint.Z q - 1 }) (by unfold setConfirmed; rw [setAt_length, HWf.len_confirmed]) $$ [Hq Hu2] as Hq
  · iframe Hq Hu2
  try wp_auto
  iapply HΦ
  rw [hk]
  simp only [succOwn]
  iframe Hq

end proof

end HraftCheck
end EtcdGrove
end Perennial

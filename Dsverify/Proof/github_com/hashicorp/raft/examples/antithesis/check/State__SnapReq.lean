/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.SnapReq`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SnapReq
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__term
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__index
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.TermLogs__Has
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.TermLogs__Get
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.SubSeq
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
theorem State.SnapReq.wp_proof
    (wp_term : Req.term.spec (GF := GF) (hG := hG))
    (wp_index : Req.index.spec (GF := GF) (hG := hG))
    (wp_has : TermLogs.Has.spec (GF := GF) (hG := hG))
    (wp_get : TermLogs.Get.spec (GF := GF) (hG := hG))
    (wp_ss : SubSeq.spec (GF := GF) (hG := hG)) :
    State.SnapReq.spec (GF := GF) (hG := hG) := by
  intro p s qp q r
  wp_start as ⟨#Hs, #Hq, %Hr⟩
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.snapReq at Hr
  obtain ⟨t, ht, Hr⟩ := bind_ok Hr
  wpx
  wp_apply wp_term qp q t $$ [Hq] as %wt %Hwt
  · iframe Hq; ipureintro; exact ht
  wpx
  wp_apply wp_term qp q t $$ [Hq] as %wt2 %Hwt2
  · iframe Hq; ipureintro; exact ht
  wpx
  wp_method_call
  try wp_auto
  wp_apply wp_has g.LedLog' s.ledLog wt2 $$ [HLedLog]
  · iexact HLedLog
  wpx
  obtain ⟨cnd, hcnd, Hr⟩ := bind_ok (m := andM _ _) Hr
  dsimp only at Hr
  obtain ⟨x1, hx1, h11, h12⟩ := andM_ok hcnd
  obtain ⟨t1, ht1, hx1⟩ := bind_ok hx1
  rw [ht] at ht1; cases ht1; cases hx1
  rw [Hwt2]
  have hbits : uint.nat (W32 1 ||| W32 8 ||| W32 16 ||| W32 32 ||| W32 64) =
      qTerm ||| qPrevLogIndex ||| qPrevLogTerm ||| qEntries ||| qCommit := by decide
  cases hh : s.ledLog.has t
  · -- not led: no entries
    have := h12 hh
    subst this
    simp only [Bool.false_eq_true, if_false] at Hr
    obtain ⟨c, hc, Hr⟩ := bind_ok (m := q.index_) Hr
    cases Hr
    wpx
    wp_apply wp_index qp q c $$ [Hq] as %wc %Hwc
    · iframe Hq; ipureintro; exact hc
    wpx
    iapply HΦ
    iunfold reqPtrOwn
    iexists _
    iframe «$r0»
    iunfold reqRO
    isplitr
    · ipureintro
      exact ⟨hbits, rfl, Hwt, rfl, rfl, rfl, rfl, Hwc, rfl, rfl⟩
    iapply logRO_nil
  · have hB := h11 hh
    obtain ⟨i, hi, hB⟩ := bind_ok hB
    obtain ⟨t2, ht2, hB⟩ := bind_ok hB
    rw [ht] at ht2; cases ht2
    obtain ⟨l, hl, hB⟩ := bind_ok hB
    cases hB
    wpx
    wp_apply wp_index qp q i $$ [Hq] as %wi %Hwi
    · iframe Hq; ipureintro; exact hi
    wpx
    wp_apply wp_term qp q t $$ [Hq] as %wt3 %Hwt3
    · iframe Hq; ipureintro; exact ht
    wpx
    wp_method_call
    try wp_auto
    wp_apply wp_get g.LedLog' s.ledLog wt3 l $$ [HLedLog] as %ll #Hll
    · iframe HLedLog; ipureintro; rw [Hwt3]; exact hl
    ihave %Hlen := logRO_len ll l $$ Hll
    wpx
    by_cases hc : i ≤ (l.length : Int)
    · rw [decide_eq_true hc] at Hr
      simp only [if_true] at Hr
      obtain ⟨t4, ht4, Hr⟩ := bind_ok (m := q.term_) Hr
      rw [ht] at ht4; cases ht4
      obtain ⟨l4, hl4, Hr⟩ := bind_ok (m := s.ledLog.get t) Hr
      rw [hl] at hl4; cases hl4
      obtain ⟨i4, hi4, Hr⟩ := bind_ok (m := q.index_) Hr
      rw [hi] at hi4; cases hi4
      obtain ⟨es, hes, Hr⟩ := bind_ok (m := subSeq l 1 i) Hr
      obtain ⟨c, hc', Hr⟩ := bind_ok (m := q.index_) Hr
      cases Hr
      rw [show decide (sint.Z wi ≤ sint.Z ll.len) = true from by rw [Hwi, Hlen]; simpa using hc]
      wpx
      wp_apply wp_term qp q t $$ [Hq] as %wt5 %Hwt5
      · iframe Hq; ipureintro; exact ht
      wpx
      wp_method_call
      try wp_auto
      wp_apply wp_get g.LedLog' s.ledLog wt5 l $$ [HLedLog] as %ll5 #Hll5
      · iframe HLedLog; ipureintro; rw [Hwt5]; exact hl
      wpx
      wp_apply wp_index qp q i $$ [Hq] as %wi5 %Hwi5
      · iframe Hq; ipureintro; exact hi
      wpx
      wp_apply wp_ss ll5 l (W64 1) wi5 es $$ [Hll5] as %el #Hel
      · iframe Hll5; ipureintro; rw [Hwi5]; exact hes
      wpx
      wp_apply wp_index qp q c $$ [Hq] as %wc %Hwc
      · iframe Hq; ipureintro; exact hc'
      wpx
      iapply HΦ
      iunfold reqPtrOwn
      iexists _
      iframe «$r0»
      iunfold reqRO
      isplitr
      · ipureintro
        exact ⟨hbits, rfl, Hwt, rfl, rfl, rfl, rfl, Hwc, rfl, rfl⟩
      iexact Hel
    · rw [decide_eq_false hc] at Hr
      simp only [Bool.false_eq_true, if_false] at Hr
      obtain ⟨c, hc', Hr⟩ := bind_ok (m := q.index_) Hr
      cases Hr
      rw [show decide (sint.Z wi ≤ sint.Z ll.len) = false from by rw [Hwi, Hlen]; simpa using hc]
      wpx
      wp_apply wp_index qp q c $$ [Hq] as %wc %Hwc
      · iframe Hq; ipureintro; exact hc'
      wpx
      iapply HΦ
      iunfold reqPtrOwn
      iexists _
      iframe «$r0»
      iunfold reqRO
      isplitr
      · ipureintro
        exact ⟨hbits, rfl, Hwt, rfl, rfl, rfl, rfl, Hwc, rfl, rfl⟩
      iapply logRO_nil

end proof

end HraftCheck
end EtcdGrove
end Perennial

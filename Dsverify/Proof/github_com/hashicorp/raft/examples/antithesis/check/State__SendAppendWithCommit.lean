/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.SendAppendWithCommit`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SendAppendWithCommit
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__term
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__commit
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.TermLogs__Get
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SendCommits
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Max
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setInt
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.AppendFact
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsAdd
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
theorem State.SendAppendWithCommit.wp_proof
    (wp_term : Req.term.spec (GF := GF) (hG := hG))
    (wp_c : Req.commit.spec (GF := GF) (hG := hG))
    (wp_get : TermLogs.Get.spec (GF := GF) (hG := hG))
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_sc : State.SendCommits.spec (GF := GF) (hG := hG))
    (wp_idx : State.idx.spec (GF := GF) (hG := hG))
    (wp_max : Max.spec (GF := GF) (hG := hG))
    (wp_si : setInt.spec (GF := GF) (hG := hG))
    (wp_af : AppendFact.spec (GF := GF) (hG := hG))
    (wp_fa : factsAdd.spec (GF := GF) (hG := hG)) :
    State.SendAppendWithCommit.spec (GF := GF) (hG := hG) := by
  intro p s n j rp r s'
  wp_start as ⟨#Hs, #Hr, %Hpre⟩
  obtain ⟨Hbd, Hpl, Hel, Hb⟩ := Hpre
  obtain ⟨bb, hbb, hW⟩ := Hbd
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.sendAppendWithCommit at Hb
  obtain ⟨t, ht, Hb⟩ := bind_ok (m := r.term_) Hb
  obtain ⟨c, hc, Hb⟩ := bind_ok (m := r.commit_) Hb
  obtain ⟨l, hl, Hb⟩ := bind_ok (m := s.ledLog.get t) Hb
  obtain ⟨sc, hsc, Hb⟩ := bind_ok (m := s.sendCommits l c t) Hb
  have hml : (s.msgs.length : Int) + 1 < 2 ^ 63 := by
    have := hW.msgs_len; rw [numBound_eq] at hbb; omega
  wpx
  wp_apply wp_term rp r t $$ [Hr] as %wt %Hwt
  · iframe Hr; ipureintro; exact ht
  wpx
  wp_apply wp_c rp r c $$ [Hr] as %wc %Hwc
  · iframe Hr; ipureintro; exact hc
  wpx
  wp_method_call
  try wp_auto
  wp_apply wp_get g.LedLog' s.ledLog wt l $$ [HLedLog] as %ll #Hll
  · iframe HLedLog; ipureintro; rw [Hwt]; exact hl
  wpx
  wp_apply wp_clone p s $$ [Hs] as %q Hq
  · iexact Hs
  wpx
  wp_apply wp_sc p s ll l wc wt sc $$ [Hs Hll]
  · iframe Hs Hll; ipureintro; rw [Hwc, Hwt]; exact hsc
  wpx
  cases sc
  · simp only [Bool.false_eq_true, if_false] at Hb
    obtain ⟨f, hf, Hb⟩ := bind_ok (m := appendFact n j r) Hb
    cases Hb
    wpx
    wp_apply wp_af n j rp r f $$ [Hr] as %gf #Hgf
    · iframe Hr; ipureintro; exact hf
    wpx
    wp_apply wp_fa g.Msgs' s.msgs gf f $$ [HMsgs Hgf] as %ml #Hml
    · iframe HMsgs Hgf; ipureintro; exact hml
    wpx
    wp_apply wp_set_msgs q s ml (factsAdd s.msgs f) $$ [Hq Hml] as Hq
    · iframe Hq Hml
    wpx
    iapply HΦ
    iexact Hq
  · simp only [if_true] at Hb
    obtain ⟨k, hk, Hb⟩ := bind_ok (m := s.idx n) Hb
    wpx
    wp_apply wp_idx p s n k $$ [Hs] as %wk %Hwk
    · iframe Hs; ipureintro; exact hk
    obtain ⟨Hwk1, Hwk2⟩ := Hwk
    have Hk0 : 0 ≤ sint.Z wk := by omega
    have hkn : sint.nat wk = k := by have := sint_nat_cast Hk0; omega
    have Hk1 : sint.Z wk < s.cfg.server.length := by rw [Hwk1]; exact_mod_cast Hwk2
    icases intsRO_at _ _ wk (by rw [HWf.len_commitIndex]; exact ⟨Hk0, Hk1⟩) $$ HCommitIndex with ⟨%w, #Hw, %Hwv⟩
    wpx
    wp_apply wp_load_at g.CommitIndex' wk w Hk0 $$ [Hw]
    · iexact Hw
    wpx
    wp_apply wp_max w wc as %wm %Hwm
    wpx
    wp_apply wp_si g.CommitIndex' s.commitIndex wk wm $$ [HCommitIndex] as %cl #Hcl
    · iframe HCommitIndex; ipureintro; rw [HWf.len_commitIndex]; exact Hk1
    wpx
    wp_apply wp_set_commitIndex q s cl (setInt s.commitIndex (sint.Z wk) (sint.Z wm)) (by unfold setInt setAt; rw [if_neg (by omega), List.length_set, HWf.len_commitIndex]) $$ [Hq Hcl] as Hq
    · iframe Hq Hcl
    wpx
    have hci : setInt s.commitIndex (sint.Z wk) (sint.Z wm) = setInt s.commitIndex k (imax (s.commitIndex[k]!) c) := by
      rw [Hwm, ← Hwk1, ← hkn, ← Hwv, Hwc]
    rw [hci]
    obtain ⟨f, hf, Hb⟩ := bind_ok (m := appendFact n j r) Hb
    cases Hb
    wpx
    wp_apply wp_af n j rp r f $$ [Hr] as %gf #Hgf
    · iframe Hr; ipureintro; exact hf
    wpx
    wp_apply wp_fa g.Msgs' s.msgs gf f $$ [HMsgs Hgf] as %ml #Hml
    · iframe HMsgs Hgf; ipureintro; exact hml
    wpx
    wp_apply wp_set_msgs q { s with commitIndex := setInt s.commitIndex k (imax (s.commitIndex[k]!) c) } ml (factsAdd s.msgs f) $$ [Hq Hml] as Hq
    · iframe Hq Hml
    wpx
    iapply HΦ
    iexact Hq

end proof

end HraftCheck
end EtcdGrove
end Perennial

/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.SeeCommit`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SeeCommit
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LedCommit
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setInt
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsHas
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__PrevOk
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__HasFirst
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__name
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsAdd
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__confirmAck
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
theorem State.SeeCommit.wp_proof
    (wp_lc : State.LedCommit.spec (GF := GF) (hG := hG))
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_si : setInt.spec (GF := GF) (hG := hG))
    (wp_fh : factsHas.spec (GF := GF) (hG := hG))
    (wp_po : State.PrevOk.spec (GF := GF) (hG := hG))
    (wp_hf : State.HasFirst.spec (GF := GF) (hG := hG))
    (wp_name : State.name.spec (GF := GF) (hG := hG))
    (wp_fa : factsAdd.spec (GF := GF) (hG := hG))
    (wp_ca : State.confirmAck.spec (GF := GF) (hG := hG)) :
    State.SeeCommit.spec (GF := GF) (hG := hG) := by
  intro p s np ns k c o
  wp_start as ⟨#Hs, Hns, %Hpre⟩
  obtain ⟨Hk0, Hk1, Hcfg, Hbd, Ho⟩ := Hpre
  obtain ⟨bb, hbb, hW⟩ := Hbd
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.seeCommit at Ho
  have hkn : 0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length := ⟨Hk0, Hk1⟩
  have hkN : sint.nat k < s.cfg.server.length := by have := sint_nat_cast Hk0; omega
  have hk' : ((sint.nat k : Nat) : Int) = sint.Z k := sint_nat_cast Hk0
  have hcb : (s.cfg.server.length : Int) < numBound := hW.cfg
  icases intsRO_at _ _ k (by rw [HWf.len_commitIndex]; exact hkn) $$ HCommitIndex with ⟨%w, #Hw, %Hwv⟩
  wpx
  wp_apply wp_load_at g.CommitIndex' k w Hk0 $$ [Hw]
  · iexact Hw
  wpx
  by_cases h0 : sint.Z c ≤ s.commitIndex[sint.nat k]!
  · rw [decide_eq_true (show sint.Z c ≤ sint.Z w by rw [Hwv]; exact h0)]
    rw [if_pos h0] at Ho; cases Ho
    wpx
    iapply HΦ; iunfold succOwn; isplitr
    · ipureintro; rfl
    iexact Hns
  rw [decide_eq_false (show ¬ sint.Z c ≤ sint.Z w by rw [Hwv]; exact h0)]
  rw [if_neg h0] at Ho
  ihave Hns2 := stateOwn_persist np ns $$ Hns
  imod Hns2 with #Hns2
  obtain ⟨lc, hlc, Ho⟩ := bind_ok (m := s.ledCommit _ _) Ho
  wpx
  wp_apply wp_lc p s k c lc $$ [Hs]
  · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, hcb, hlc⟩
  wpx
  cases lc
  · simp only [Bool.false_eq_true, if_false] at Ho
    icases pendingRO_at _ _ k (by rw [HWf.len_pending]; exact hkn) $$ HPending with ⟨%v, #Hv, #Hpv⟩
    wpx
    wp_apply wp_load_at g.Pending' k v Hk0 $$ [Hv]
    · iexact Hv
    wpx
    irevert Hpv
    cases hpk : s.pending[sint.nat k]! with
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
      have hN := numBound_eq
      unfold bigOk at hpl
      wpx
      wp_apply wp_load_at g.Pending' k v Hk0 $$ [Hv]
      · iexact Hv
      wpx
      iunfold factRO at Hm
      icases Hm with ⟨%Hmr, #Hme⟩
      ihave %Hml := logRO_len _ _ $$ Hme
      have hlast : sint.Z (gm.PrevLogIndex' + gm.Entries'.len) = m.prevLogIndex + m.entries.length := by
        rw [sint_add (by rw [Hmr.2.2.2.2.2.2.1, Hml]; omega) (by rw [Hmr.2.2.2.2.2.2.1, Hml]; omega),
          Hmr.2.2.2.2.2.2.1, Hml]
      wp_apply wp_fh g.Msgs' s.msgs gm m $$ [HMsgs Hme]
      · iframe HMsgs; iunfold factRO; iframe Hme; ipureintro; exact Hmr
      wpx
      cases h1 : factsHas s.msgs m
      · rw [h1] at Ho; simp only [Bool.not_false, if_true] at Ho; cases Ho
        wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
      rw [h1] at Ho; simp only [Bool.not_true, Bool.false_eq_true, if_false] at Ho
      icases intsRO_at _ _ k (by rw [HWf.len_currentTerm]; exact hkn) $$ HCurrentTerm with ⟨%wct, #Hct, %Hctv⟩
      wpx
      wp_apply wp_load_at g.CurrentTerm' k wct Hk0 $$ [Hct]
      · iexact Hct
      wpx
      by_cases h2 : s.currentTerm[sint.nat k]! = m.term
      · rw [decide_eq_true (show wct = gm.Term' by rw [sint_eq_iff, Hctv, Hmr.2.2.2.1]; exact h2)]
        rw [if_neg (by simp [h2])] at Ho
        obtain ⟨po, hpo, Ho⟩ := bind_ok (m := s.prevOk _ _) Ho
        wpx
        wp_apply wp_po p s k gm m po $$ [Hs Hme]
        · iframe Hs; iunfold factRO; iframe Hme; ipureintro; exact ⟨Hmr, Hk0, Hk1, hpo⟩
        wpx
        cases po
        · simp only [Bool.not_false, if_true] at Ho; cases Ho
          wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
        simp only [Bool.not_true, Bool.false_eq_true, if_false] at Ho
        obtain ⟨hfv, hhf, Ho⟩ := bind_ok (m := s.hasFirst _ _ _) Ho
        wpx
        wp_apply wp_hf p s k gm m gm.Entries'.len hfv $$ [Hs Hme]
        · iframe Hs; iunfold factRO; iframe Hme; ipureintro
          refine ⟨Hmr, Hk0, Hk1, by unfold bigOk; omega, by unfold bigOk; rw [Hml]; omega, by rw [Hml]; exact hhf⟩
        wpx
        cases hfv
        · simp only [Bool.not_false, if_true] at Ho; cases Ho
          wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
        simp only [Bool.not_true, Bool.false_eq_true, if_false] at Ho
        have hml : (s.msgs.length : Int) + 1 < 2 ^ 63 := by have := hW.msgs_len; omega
        wpx
        wp_apply wp_clone np ns $$ [Hns2] as %q Hq
        · iexact Hns2
        wpx
        wp_apply wp_name p s k $$ [Hs]
        · iframe Hs; ipureintro; exact hkn
        wpx
        wp_apply wp_fa g.Msgs' s.msgs _ { type := go!"ack", src := s.name (sint.nat k), dst := m.src, term := m.term, index := m.prevLogIndex + m.entries.length } $$ [HMsgs] as %ml #Hml
        · iframe HMsgs
          isplitl
          · iunfold factRO
            isplitr
            · ipureintro
              exact ⟨rfl, rfl, Hmr.2.1, Hmr.2.2.2.1, rfl, rfl, rfl, rfl, rfl, hlast⟩
            iapply logRO_nil
          ipureintro; exact hml
        wpx
        wp_apply wp_set_msgs q ns ml _ $$ [Hq Hml] as Hq
        · iframe Hq Hml
        wpx
        wp_apply wp_ca p s k gm.Term' (gm.PrevLogIndex' + gm.Entries'.len) $$ [Hs] as %cl #Hcl
        · iframe Hs; ipureintro; exact hkn
        wpx
        wp_apply wp_set_confirmed q { ns with msgs := factsAdd s.msgs { type := go!"ack", src := s.name (sint.nat k), dst := m.src, term := m.term, index := m.prevLogIndex + m.entries.length } } cl (s.confirmAck (sint.nat k) (sint.Z gm.Term') (sint.Z (gm.PrevLogIndex' + gm.Entries'.len))) (by unfold State.confirmAck setConfirmed setAt; rw [if_neg (by omega), List.length_set, HWf.len_confirmed, Hcfg]) $$ [Hq Hcl] as Hq
        · iframe Hq Hcl
        wpx
        by_cases h3 : sint.Z c ≤ m.commit
        · rw [decide_eq_true (show sint.Z c ≤ sint.Z gm.Commit' by rw [Hmr.2.2.2.2.2.2.2.2.1]; exact h3)]
          rw [if_neg (by simpa using h3)] at Ho; cases Ho
          wpx
          wp_apply wp_si g.CommitIndex' s.commitIndex k c $$ [HCommitIndex] as %out #Hout
          · iframe HCommitIndex; ipureintro; rw [HWf.len_commitIndex]; exact Hk1
          wpx
          wp_apply wp_set_commitIndex q { ns with msgs := factsAdd s.msgs { type := go!"ack", src := s.name (sint.nat k), dst := m.src, term := m.term, index := m.prevLogIndex + m.entries.length }, confirmed := s.confirmAck (sint.nat k) (sint.Z gm.Term') (sint.Z (gm.PrevLogIndex' + gm.Entries'.len)) } out (setInt s.commitIndex (sint.Z k) (sint.Z c)) (by unfold setInt setAt; rw [if_neg (by omega), List.length_set, HWf.len_commitIndex, Hcfg]) $$ [Hq Hout] as Hq
          · iframe Hq Hout
          wpx
          iapply HΦ
          iunfold succOwn
          rw [hk', Hmr.2.2.2.1, hlast]
          isplitr
          · ipureintro; rfl
          iexact Hq
        · rw [decide_eq_false (show ¬ sint.Z c ≤ sint.Z gm.Commit' by rw [Hmr.2.2.2.2.2.2.2.2.1]; exact h3)]
          rw [if_pos (by simpa using h3)] at Ho; cases Ho
          wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
      · rw [decide_eq_false (show wct ≠ gm.Term' by rw [Ne, sint_eq_iff, Hctv, Hmr.2.2.2.1]; exact h2)]
        rw [if_pos (by simpa [bne_iff_ne] using h2)] at Ho; cases Ho
        wpx; iapply HΦ; iunfold succOwn; ipureintro; rfl
  · simp only [if_true] at Ho
    cases Ho
    wpx
    wp_apply wp_clone np ns $$ [Hns2] as %q Hq
    · iexact Hns2
    wpx
    wp_apply wp_si g.CommitIndex' s.commitIndex k c $$ [HCommitIndex] as %out #Hout
    · iframe HCommitIndex; ipureintro; rw [HWf.len_commitIndex]; exact Hk1
    wpx
    wp_apply wp_set_commitIndex q ns out (setInt s.commitIndex (sint.Z k) (sint.Z c)) (by unfold setInt setAt; rw [if_neg (by omega), List.length_set, HWf.len_commitIndex, Hcfg]) $$ [Hq Hout] as Hq
    · iframe Hq Hout
    wpx
    iapply HΦ
    iunfold succOwn
    rw [hk']
    isplitr
    · ipureintro; rfl
    iexact Hq

end proof

end HraftCheck
end EtcdGrove
end Perennial

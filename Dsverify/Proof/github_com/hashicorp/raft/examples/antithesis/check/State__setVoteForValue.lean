/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.setVoteForValue`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__setVoteForValue
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SetVoteFor
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsP2Laws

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

theorem State.setVoteForValue.wp_proof (wp_SetVoteFor : State.SetVoteFor.spec (GF := GF) (hG := hG)) :
    State.setVoteForValue.spec (GF := GF) (hG := hG) := by
  intro p s k gv v o
  wp_start as ⟨#Hs, %Hr⟩
  obtain ⟨hk0, hk1, hv, hr⟩ := Hr
  obtain ⟨hv1, hv2, hv3⟩ := hv
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.setVoteForValue at hr
  wp_auto
  cases hs : gv.IsStr'
  · -- a number
    rw [hv1] at hs
    simp only [hs, Bool.not_false, ite_true] at hr
    icases intsRO_at g.VoteTerm' s.voteTerm k (by rw [HWf.len_voteTerm]; exact ⟨hk0, hk1⟩) $$ HVoteTerm with ⟨%w1, #Hw1, %Hw1v⟩
    icases intsRO_at g.CurrentTerm' s.currentTerm k (by rw [HWf.len_currentTerm]; exact ⟨hk0, hk1⟩) $$ HCurrentTerm with ⟨%w2, #Hw2, %Hw2v⟩
    try wp_auto
    wp_apply wp_load_at g.VoteTerm' k w1 hk0 $$ [Hw1]
    · iexact Hw1
    try iintro -
    try wp_auto
    wp_apply wp_load_at g.CurrentTerm' k w2 hk0 $$ [Hw2]
    · iexact Hw2
    try iintro -
    try wp_auto
    wp_if_destruct
    · try wp_auto
      have : (s.voteTerm[sint.nat k]! == s.currentTerm[sint.nat k]!) = true := by
        rw [← Hw1v, ← Hw2v]; simp only [beq_iff_eq]; first | rfl | rw [Hif]
      rw [this] at hr; simp at hr; subst hr
      iapply HΦ; simp only [succOwn]; iempintro
    have hne : (s.voteTerm[sint.nat k]! == s.currentTerm[sint.nat k]!) = false := by
      rw [← Hw1v, ← Hw2v]; simp; intro h; apply Hif; word
    rw [hne] at hr; simp only [Bool.false_eq_true, ite_false] at hr
    have hnv : s.msgs.any (fun m => m.type == go!"vote") = false := by
      cases h : s.msgs.any (fun m => m.type == go!"vote")
      · rfl
      · rw [h] at hr; simp [evalError, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hr
    rw [hnv] at hr; simp at hr; subst hr
    iunfold factsRO at HMsgs
    icases HMsgs with ⟨%gs, #Hgs, #Hrel⟩
    ihave %Hlen := ownSlice_len $$ Hgs
    ihave %Hl := BigSepL2.bigSepL2_length $$ Hrel
    try wp_auto
    ihave IH : iprop(∃ (n : w64) (y : G.Fact),
        "i" ∷ i_ptr ↦ n ∗ "m" ∷ m_ptr ↦ y ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z g.Msgs'.len⌝) $$ [i m]
    · iexists _, _
      iframe
      ipureintro
      exact ⟨by word, by word⟩
    wp_for IH
    wp_if_destruct
    · have Hif : sint.Z n < sint.Z g.Msgs'.len := by simpa using Hif
      have Hlt : sint.nat n < gs.length := by rw [Hlen.1]; word
      have Hlt' : sint.nat n < s.msgs.length := Hl ▸ Hlt
      obtain ⟨y0, Hy⟩ : ∃ y, gs[sint.nat n]? = some y := ⟨_, List.getElem?_eq_getElem Hlt⟩
      obtain ⟨x', Hx'⟩ : ∃ x', s.msgs[sint.nat n]? = some x' := ⟨_, List.getElem?_eq_getElem Hlt'⟩
      ihave #Hyx := BigSepL2.bigSepL2_lookup (Φ := fun _ g x => factRO (GF := GF) g x) Hy Hx' $$ Hrel
      iunfold factRO at Hyx
      icases Hyx with ⟨%Hyr, -⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z g.Msgs'.len from ⟨Hn.1, Hif⟩))]
      wp_apply wp_load_slice_index g.Msgs' (sint.Z n) gs DFrac.discard y0 Hn.1 $$ [Hgs] as -
      · isplitr
        · iexact Hgs
        ipureintro; exact Hy
      try wp_auto
      wp_if_destruct
      · exfalso
        have : x'.type = go!"vote" := by rw [← Hyr.1]; exact Hif
        have hm := List.any_eq_false.1 hnv x' (List.mem_of_getElem? Hx')
        simp [this] at hm
      · try wp_auto
        wp_for_post
        iframe
        iexists _, _
        iframe
        ipureintro
        exact ⟨by word, by word⟩
    · have hP : ¬ sint.Z n < sint.Z g.Msgs'.len := by intro h; apply Hif; simp [h]
      try wp_auto
      iapply HΦ; simp only [succOwn]; iempintro
  · -- a string: `SetVoteFor(k, v.Str)`
    rw [hv1] at hs
    simp only [hs, Bool.not_true, Bool.false_eq_true, ite_false] at hr
    try wp_auto
    wp_apply wp_SetVoteFor p s k gv.Str' o $$ [Hs] as %q %ok Hq
    · iframe Hs; ipureintro; exact ⟨hk0, hk1, by rw [hv2]; simpa using hr⟩
    try wp_auto
    iapply HΦ; iexact Hq

end proof

end HraftCheck
end EtcdGrove
end Perennial

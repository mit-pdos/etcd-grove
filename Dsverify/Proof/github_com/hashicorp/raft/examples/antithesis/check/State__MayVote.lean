/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.MayVote`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__MayVote
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__UpToDate
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.RaftOpLaws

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

/-- `MayVote`'s test of a fact. -/
def State.MayVote_P (s : State) (k : Nat) (c : Str) (m : Fact) : Bool :=
  m.type == go!"vote" && m.src == c && m.term == s.currentTerm[k]! && s.upToDate m k

theorem State.MayVote_any_take_succ {α : Type} (f : α → Bool) (l : List α) (n : Nat) (x : α)
    (h : l[n]? = some x) : (l.take (n + 1)).any f = ((l.take n).any f || f x) := by
  rw [List.take_add_one, List.any_append, h]
  simp

theorem State.MayVote.wp_proof (wp_UpToDate : State.UpToDate.spec (GF := GF) (hG := hG)) :
    State.MayVote.spec (GF := GF) (hG := hG) := by
  intro p s k c
  wp_start as ⟨#Hs, %Hk⟩
  ihave #Hs' := Hs
  iunfold stateRO at Hs'
  iNamed Hs'
  iNamed Hf
  iStructNamed Hp
  iunfold factsRO at HMsgs
  icases HMsgs with ⟨%gms, #Hgms, #Hmrel⟩
  ihave %Hml := ownSlice_len $$ Hgms
  ihave %hmgl := BigSepL2.bigSepL2_length $$ Hmrel
  have hml : sint.Z g.Msgs'.len = s.msgs.length := by rw [← hmgl, Hml.1]; word
  icases intsRO_at g.CurrentTerm' s.currentTerm k ⟨Hk.1, by rw [HWf.len_currentTerm]; exact Hk.2⟩ $$ HCurrentTerm with ⟨%w, #Hwa, %Hw⟩
  wp_auto
  ihave IJ : iprop(∃ (n : w64) (av : G.Fact) (fv : Bool),
      "i" ∷ i_ptr ↦ n ∗ "m" ∷ m_ptr ↦ av ∗ "found" ∷ found_ptr ↦ fv ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z g.Msgs'.len ∧
        fv = (s.msgs.take (sint.nat n)).any (State.MayVote_P s (sint.nat k) c)⌝)
      $$ [i m found]
  · iexists _, _, _
    iframe
    ipureintro
    refine ⟨by word, by word, by rw [show sint.nat (W64 0) = 0 from rfl]; simp⟩
  wp_for IJ
  obtain ⟨hn0, hn1, hfv⟩ := Hn
  wp_if_destruct
  · rw [hml] at Hif
    have hlt2 : sint.nat n < s.msgs.length := by word
    have hn1' : sint.nat (n + W64 1) = sint.nat n + 1 := by word
    have hq0 : 0 ≤ sint.Z (n + W64 1) := by word
    have hq1 : sint.Z (n + W64 1) ≤ sint.Z g.Msgs'.len := by rw [hml]; word
    have hlt2' : sint.nat n < gms.length := by rw [hmgl]; exact hlt2
    obtain ⟨ga, Hga⟩ : ∃ ga, gms[sint.nat n]? = some ga := ⟨_, List.getElem?_eq_getElem hlt2'⟩
    obtain ⟨la, Hla⟩ : ∃ la, s.msgs[sint.nat n]? = some la := ⟨_, List.getElem?_eq_getElem hlt2⟩
    ihave #Hfa := BigSepL2.bigSepL2_lookup (Φ := fun _ g f => factRO (GF := GF) g f) Hga Hla $$ Hmrel
    ihave #Hfa' := Hfa
    iunfold factRO at Hfa'
    icases Hfa' with ⟨%hra, -⟩
    obtain ⟨h1, h2, -, h4, -⟩ := hra
    have hstep := State.MayVote_any_take_succ (State.MayVote_P s (sint.nat k) c) s.msgs (sint.nat n) la Hla
    wp_apply wp_load_index g.Msgs' n gms ga hn0 Hga $$ [Hgms]
    · iexact Hgms
    try wp_auto
    by_cases h0 : ga.Type' = go!"vote"
    · rw [decide_eq_true h0]
      try wp_auto
      by_cases h1' : ga.Src' = c
      · rw [decide_eq_true h1']
        try wp_auto
        wp_apply wp_load_at _ _ w Hk.1 $$ [Hwa]
        · iexact Hwa
        try iintro -
        try wp_auto
        by_cases h3 : ga.Term' = w
        · rw [decide_eq_true h3]
          try wp_auto
          wp_apply wp_UpToDate p s ga la k $$ [Hs Hfa]
          · iframe Hs Hfa; ipureintro; exact Hk
          have hP : State.MayVote_P s (sint.nat k) c la = s.upToDate la (sint.nat k) := by
            unfold State.MayVote_P
            have e1 : (la.type == go!"vote") = true := by rw [← h1, h0]; rfl
            have e2 : (la.src == c) = true := by rw [← h2, h1']; simp
            have e3 : (la.term == s.currentTerm[sint.nat k]!) = true := by rw [← h4, ← Hw, h3]; simp
            rw [e1, e2, e3]; rfl
          cases hu : s.upToDate la (sint.nat k)
          · try wp_auto
            wp_for_post
            iframe
            iexists _, _, _
            iframe
            ipureintro
            refine ⟨hq0, hq1, ?_⟩
            rw [hn1', hstep, hP, hu, ← hfv]; simp
          · try wp_auto
            wp_for_post
            iframe
            iexists _, _, _
            iframe
            ipureintro
            refine ⟨hq0, hq1, ?_⟩
            rw [hn1', hstep, hP, hu]; simp
        · rw [decide_eq_false h3]
          have hP : State.MayVote_P s (sint.nat k) c la = false := by
            unfold State.MayVote_P
            have e3 : (la.term == s.currentTerm[sint.nat k]!) = false := by
              rw [← h4, ← Hw]; simp; intro h; exact h3 (by word)
            rw [e3]; simp
          try wp_auto
          wp_for_post
          iframe
          iexists _, _, _
          iframe
          ipureintro
          refine ⟨hq0, hq1, ?_⟩
          rw [hn1', hstep, hP, ← hfv]; simp
      · rw [decide_eq_false h1']
        have hP : State.MayVote_P s (sint.nat k) c la = false := by
          unfold State.MayVote_P
          have e2 : (la.src == c) = false := by rw [← h2]; simpa using h1'
          rw [e2]; simp
        try wp_auto
        wp_for_post
        iframe
        iexists _, _, _
        iframe
        ipureintro
        refine ⟨hq0, hq1, ?_⟩
        rw [hn1', hstep, hP, ← hfv]; simp
    · rw [decide_eq_false h0]
      have hP : State.MayVote_P s (sint.nat k) c la = false := by
        unfold State.MayVote_P
        have e1 : (la.type == go!"vote") = false := by rw [← h1]; simpa using h0
        rw [e1]; simp
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _
      iframe
      ipureintro
      refine ⟨hq0, hq1, ?_⟩
      rw [hn1', hstep, hP, ← hfv]; simp
  · try wp_auto
    have hnx : sint.nat n = s.msgs.length := by rw [hml] at hn1 Hif; word
    rw [hnx, List.take_length] at hfv
    rw [hfv, show s.mayVote (sint.nat k) c = s.msgs.any (State.MayVote_P s (sint.nat k) c) from rfl]
    iapply HΦ; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial

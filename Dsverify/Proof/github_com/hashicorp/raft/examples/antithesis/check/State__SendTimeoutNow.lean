/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.SendTimeoutNow`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SendTimeoutNow
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__name
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsAdd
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

theorem State.SendTimeoutNow.wp_proof
    (wp_name : State.name.spec (GF := GF) (hG := hG))
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_factsAdd : factsAdd.spec (GF := GF) (hG := hG)) :
    State.SendTimeoutNow.spec (GF := GF) (hG := hG) := by
  intro p s k j o
  wp_start as ⟨#Hs, %Hk⟩
  obtain ⟨hk0, hkn, hB, Ho⟩ := Hk
  subst Ho
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  have hkN : sint.nat k < s.cfg.server.length := by word
  have hk' : ¬ sint.Z k < 0 := by omega
  have hk : ((sint.nat k : Nat) : Int) = sint.Z k := by word
  ihave #HL0 := HLeaders
  iunfold leadersRO at HL0
  icases HL0 with ⟨%gs, #Hgs, %Hrel⟩
  ihave %Hlen := ownSlice_len $$ Hgs
  have Hbl := Hrel.length_eq
  try wp_auto
  wp_apply wp_name p s k $$ [Hs]
  · iframe Hs; ipureintro; exact ⟨hk0, hkn⟩
  try wp_auto
  ihave IH : iprop(∃ (n : w64) (y : G.LeaderRec) (fb : Bool),
      "i" ∷ i_ptr ↦ n ∗ "l" ∷ l_ptr ↦ y ∗ "led" ∷ led_ptr ↦ fb ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z g.Leaders'.len ∧
        fb = (s.leaders.take (sint.nat n)).any (fun l => l.server == s.name (sint.nat k))⌝) $$ [i l led]
  · iexists _, _, _
    iframe
    ipureintro
    refine ⟨by word, by word, by rw [show sint.nat (W64 0) = 0 from rfl]; simp⟩
  wp_for IH
  wp_if_destruct
  · have Hlt : sint.nat n < gs.length := by rw [Hlen.1]; word
    have Hlt' : sint.nat n < s.leaders.length := Hbl ▸ Hlt
    obtain ⟨y0, Hy⟩ : ∃ y, gs[sint.nat n]? = some y := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hyr := forall₂_getElem Hrel (sint.nat n) Hlt Hlt'
    rw [Option.some.inj ((List.getElem?_eq_getElem Hlt).symm.trans Hy)] at Hyr
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z g.Leaders'.len from ⟨Hn.1, Hif⟩))]
    wp_apply wp_load_slice_index g.Leaders' (sint.Z n) gs DFrac.discard y0 Hn.1 $$ [Hgs] as -
    · isplitr
      · iexact Hgs
      ipureintro; exact Hy
    try wp_auto
    have htake : List.take (sint.nat (n + W64 1)) s.leaders = List.take (sint.nat n) s.leaders ++ [s.leaders[sint.nat n]] := by
      rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word, List.take_add_one, List.getElem?_eq_getElem Hlt']; rfl
    have hS := Hyr.1
    wp_if_destruct
    · have hS' := Hif
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [htake, List.any_append, ← Hn.2.2]
      generalize s.leaders[sint.nat n] = mm at hS ⊢
      simp [← hS, hS']
    · have hS' := Hif
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [htake, List.any_append, ← Hn.2.2]
      generalize s.leaders[sint.nat n] = mm at hS ⊢
      simp [← hS, hS']
  · have hnx : sint.nat n = s.leaders.length := by rw [← Hbl, Hlen.1]; word
    have hfb : fb = s.leaders.any (fun l => l.server == s.name (sint.nat k)) := by
      rw [Hn.2.2, hnx, List.take_length]
    try wp_auto
    cases hf : fb
    · try wp_auto
      iapply HΦ
      unfold State.sendTimeoutNow
      simp only [← hfb, hf, Bool.not_false, ↓reduceIte]
      simp only [succOwn]; ipureintro; trivial
    · try wp_auto
      wp_if_destruct
      · have hj := Hif
        try wp_auto
        iapply HΦ
        unfold State.sendTimeoutNow
        simp only [← hfb, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hj, beq_self_eq_true]
        simp only [succOwn]; ipureintro; trivial
      · have hj := Hif
        try wp_auto
        wp_apply wp_clone p s $$ [Hs] as %q Hq
        · iexact Hs
        try wp_auto
        wp_apply wp_factsAdd g.Msgs' s.msgs _ ({ type := go!"timeoutnow", src := s.name (sint.nat k), dst := j } : Fact) $$ [HMsgs] as %u #Hu
        · iframe HMsgs
          isplitl
          · iunfold factRO
            isplitr
            · ipureintro; simp [factRel]
            iunfold logRO
            iexists []
            isplitr
            · iapply ownSlice_nil
            ipureintro; exact .nil
          ipureintro; exact hB.msgs_len
        try wp_auto
        wp_apply wp_set_msgs q s u _ $$ [Hq Hu] as Hq
        · iframe Hq Hu
        try wp_auto
        iapply HΦ
        unfold State.sendTimeoutNow
        have hjb : (j == s.name (sint.nat k)) = false := by simpa using hj
        simp only [← hfb, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hjb]
        simp only [succOwn]
        iframe Hq

end proof

end HraftCheck
end EtcdGrove
end Perennial

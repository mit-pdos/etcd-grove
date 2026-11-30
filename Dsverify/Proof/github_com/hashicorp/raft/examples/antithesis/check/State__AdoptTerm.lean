/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.AdoptTerm`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__AdoptTerm
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setInt
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setStr
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setBool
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

theorem State.AdoptTerm.wp_proof
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_setInt : setInt.spec (GF := GF) (hG := hG))
    (wp_setStr : setStr.spec (GF := GF) (hG := hG))
    (wp_setBool : setBool.spec (GF := GF) (hG := hG)) :
    State.AdoptTerm.spec (GF := GF) (hG := hG) := by
  intro p s k t o
  wp_start as ⟨#Hs, %Hk⟩
  obtain ⟨hk0, hkn, Ho⟩ := Hk
  subst Ho
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  have hkN : sint.nat k < s.cfg.server.length := by word
  have hk' : ¬ sint.Z k < 0 := by omega
  have hk : ((sint.nat k : Nat) : Int) = sint.Z k := by word
  ihave #HCfg0 := HCfg
  iunfold configRO at HCfg0
  icases HCfg0 with ⟨%gc, #Hc, #Hsrv, %Hcf⟩
  iStructNamed Hc
  iunfold strsRO at Hsrv
  ihave %Hsl := ownSlice_len $$ Hsrv
  icases intsRO_at g.CurrentTerm' s.currentTerm k (by rw [HWf.len_currentTerm]; exact ⟨hk0, hkn⟩) $$ HCurrentTerm with ⟨%w, #Hw, %Hwv⟩
  try wp_auto
  wp_apply wp_load_at g.CurrentTerm' k w hk0 $$ [Hw]
  · iexact Hw
  try iintro -
  try wp_auto
  wp_if_destruct
  · try wp_auto
    have hlen : (s.cfg.server.length : Int) = sint.Z gc.Server'.len := by rw [Hsl.1]; word
    ihave IH : iprop(∃ (n : w64) (jv : w64) (sb : Bool),
        "i" ∷ i_ptr ↦ n ∗ "j" ∷ j_ptr ↦ jv ∗ "some" ∷ some_ptr ↦ sb ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z gc.Server'.len ∧
          sb = (List.range (sint.nat n)).any (adoptPred s (sint.nat k) (sint.Z t))⌝) $$ [i j some]
    · iexists _, _, _
      iframe
      ipureintro
      refine ⟨by word, by word, by rw [show sint.nat (W64 0) = 0 from rfl]; simp⟩
    wp_for IH
    wp_if_destruct
    · have Hlt : sint.nat n < s.cfg.server.length := by rw [Hsl.1]; word
      obtain ⟨z, Hz⟩ : ∃ z, s.cfg.server[sint.nat n]? = some z := ⟨_, List.getElem?_eq_getElem Hlt⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z gc.Server'.len from ⟨Hn.1, Hif⟩))]
      wp_apply wp_load_slice_index gc.Server' (sint.Z n) s.cfg.server DFrac.discard z Hn.1 $$ [Hsrv] as -
      · isplitr
        · iexact Hsrv
        ipureintro; exact Hz
      try wp_auto
      have hrange : List.range (sint.nat (n + W64 1)) = List.range (sint.nat n) ++ [sint.nat n] := by
        rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word, List.range_succ]
      wp_if_destruct
      · have hnk : sint.nat n = sint.nat k := by have := Hif; word
        try wp_auto
        wp_for_post
        iframe
        iexists _, _, _
        iframe
        ipureintro
        refine ⟨by word, by word, ?_⟩
        rw [hrange, List.any_append, ← Hn.2.2]
        simp only [List.any_cons, List.any_nil, Bool.or_false]
        rw [show sint.nat n = sint.nat k from hnk, adoptPred_self]; simp
      · have hnk : sint.nat n ≠ sint.nat k := by intro h; apply Hif; word
        try wp_auto
        icases intsRO_at g.CurrentTerm' s.currentTerm n (by rw [HWf.len_currentTerm]; exact ⟨Hn.1, by omega⟩) $$ HCurrentTerm with ⟨%w2, #Hw2, %Hw2v⟩
        wp_apply wp_load_at g.CurrentTerm' n w2 Hn.1 $$ [Hw2]
        · iexact Hw2
        try iintro -
        try wp_auto
        wp_if_destruct
        · have hge := Hif
          try wp_auto
          wp_for_post
          iframe
          iexists _, _, _
          iframe
          ipureintro
          refine ⟨by word, by word, ?_⟩
          rw [hrange, List.any_append, ← Hn.2.2]
          simp only [List.any_cons, List.any_nil, Bool.or_false]
          rw [adoptPred_ge s hnk (by rw [← Hw2v]; omega)]; simp
        · have hge := Hif
          try wp_auto
          wp_for_post
          iframe
          iexists _, _, _
          iframe
          ipureintro
          refine ⟨by word, by word, ?_⟩
          rw [hrange, List.any_append, ← Hn.2.2]
          simp only [List.any_cons, List.any_nil, Bool.or_false]
          rw [adoptPred_lt s (by rw [← Hw2v]; omega)]; simp
    · have hnx : sint.nat n = s.cfg.server.length := by rw [Hsl.1]; word
      have hsb : sb = (List.range s.cfg.server.length).any (fun j => j != sint.nat k && decide (s.currentTerm[j]! ≥ sint.Z t)) := by
        rw [adoptTerm_some, Hn.2.2, hnx]
      try wp_auto
      cases hf : sb
      · try wp_auto
        iapply HΦ
        unfold State.adoptTerm
        rw [ite_eq_right_of_eq_false _ _ (eq_false (nd_false (by omega)))]
        simp only [← hsb, hf, Bool.not_false, ↓reduceIte]
        simp only [succOwn]; ipureintro; trivial
      · try wp_auto
        wp_apply wp_clone p s $$ [Hs] as %q Hq
        · iexact Hs
        try wp_auto
        wp_apply wp_setInt g.CurrentTerm' s.currentTerm k t $$ [HCurrentTerm] as %u1 #Hu1
        · iframe HCurrentTerm; ipureintro; rw [HWf.len_currentTerm]; exact hkn
        try wp_auto
        wp_apply wp_set_currentTerm q s u1 (setInt s.currentTerm (sint.Z k) (sint.Z t)) (by unfold setInt; rw [setAt_length, HWf.len_currentTerm]) $$ [Hq Hu1] as Hq
        · iframe Hq Hu1
        try wp_auto
        wp_apply wp_setStr g.Role' s.role k go!"follower" $$ [HRole] as %u2 #Hu2
        · iframe HRole; ipureintro; rw [HWf.len_role]; exact hkn
        try wp_auto
        wp_apply wp_set_role q ({ s with currentTerm := setInt s.currentTerm (sint.Z k) (sint.Z t) }) u2 (setStr s.role (sint.Z k) go!"follower") (by unfold setStr; rw [setAt_length, HWf.len_role]) $$ [Hq Hu2] as Hq
        · iframe Hq Hu2
        try wp_auto
        wp_apply wp_setBool g.Transfer' s.transfer k false $$ [HTransfer] as %u3 #Hu3
        · iframe HTransfer; ipureintro; rw [HWf.len_transfer]; exact hkn
        try wp_auto
        wp_apply wp_set_transfer q ({ s with currentTerm := setInt s.currentTerm (sint.Z k) (sint.Z t), role := setStr s.role (sint.Z k) go!"follower" }) u3 (setBool s.transfer (sint.Z k) false) (by unfold setBool; rw [setAt_length, HWf.len_transfer]) $$ [Hq Hu3] as Hq
        · iframe Hq Hu3
        try wp_auto
        iapply HΦ
        unfold State.adoptTerm
        rw [ite_eq_right_of_eq_false _ _ (eq_false (nd_false (by omega)))]
        simp only [← hsb, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hk]
        simp only [succOwn]
        unfold follower
        iframe Hq
  · try wp_auto
    iapply HΦ
    unfold State.adoptTerm
    rw [ite_eq_left_of_eq_true _ _ (eq_true (nd_true (show ¬ (sint.Z t > s.currentTerm[sint.nat k]!) by omega)))]
    simp only [succOwn]; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial

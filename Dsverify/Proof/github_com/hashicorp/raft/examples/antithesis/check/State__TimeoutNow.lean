/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.TimeoutNow`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__TimeoutNow
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__name
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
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

theorem State.TimeoutNow.wp_proof
    (wp_name : State.name.spec (GF := GF) (hG := hG))
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_setStr : setStr.spec (GF := GF) (hG := hG))
    (wp_setBool : setBool.spec (GF := GF) (hG := hG)) :
    State.TimeoutNow.spec (GF := GF) (hG := hG) := by
  intro p s k o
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
  ihave #HM0 := HMsgs
  iunfold factsRO at HM0
  icases HM0 with ⟨%gs, #Hgs, #Hb⟩
  ihave %Hlen := ownSlice_len $$ Hgs
  ihave %Hbl := BigSepL2.bigSepL2_length $$ Hb
  try wp_auto
  wp_apply wp_name p s k $$ [Hs]
  · iframe Hs; ipureintro; exact ⟨hk0, hkn⟩
  try wp_auto
  ihave IH : iprop(∃ (n : w64) (y : G.Fact) (fb : Bool),
      "i" ∷ i_ptr ↦ n ∗ "m" ∷ m_ptr ↦ y ∗ "found" ∷ found_ptr ↦ fb ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z g.Msgs'.len ∧
        fb = (s.msgs.take (sint.nat n)).any (fun m => m.type == go!"timeoutnow" && m.dst == s.name (sint.nat k))⌝) $$ [i m found]
  · iexists _, _, _
    iframe
    ipureintro
    refine ⟨by word, by word, by rw [show sint.nat (W64 0) = 0 from rfl]; simp⟩
  wp_for IH
  wp_if_destruct
  · have Hlt : sint.nat n < gs.length := by rw [Hlen.1]; word
    have Hlt' : sint.nat n < s.msgs.length := Hbl ▸ Hlt
    icases bigSepL2_at (fun g f => factRO (GF := GF) g f) gs s.msgs (sint.nat n) Hlt' $$ Hb with ⟨%y0, %Hy, #Hyf⟩
    iunfold factRO at Hyf
    icases Hyf with ⟨%Hyr, -⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z g.Msgs'.len from ⟨Hn.1, Hif⟩))]
    wp_apply wp_load_slice_index g.Msgs' (sint.Z n) gs DFrac.discard y0 Hn.1 $$ [Hgs] as -
    · isplitr
      · iexact Hgs
      ipureintro; exact Hy
    try wp_auto
    have htake : List.take (sint.nat (n + W64 1)) s.msgs = List.take (sint.nat n) s.msgs ++ [s.msgs[sint.nat n]!] := by
      rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word, List.take_add_one, List.getElem?_eq_getElem Hlt',
        List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem Hlt']; rfl
    have hT := Hyr.1
    have hD := Hyr.2.2.1
    wp_if_destruct
    · have hT' := Hif
      try wp_auto
      wp_if_destruct
      · have hD' := Hif
        try wp_auto
        wp_for_post
        iframe
        iexists _, _, _
        iframe
        ipureintro
        refine ⟨by word, by word, ?_⟩
        rw [htake, List.any_append, ← Hn.2.2]
        generalize s.msgs[sint.nat n]! = mm at hT hD ⊢
        simp [← hT, ← hD, hT', hD']
      · have hD' := Hif
        try wp_auto
        wp_for_post
        iframe
        iexists _, _, _
        iframe
        ipureintro
        refine ⟨by word, by word, ?_⟩
        rw [htake, List.any_append, ← Hn.2.2]
        generalize s.msgs[sint.nat n]! = mm at hT hD ⊢
        simp [← hT, ← hD, hT', hD']
    · have hT' := Hif
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [htake, List.any_append, ← Hn.2.2]
      generalize s.msgs[sint.nat n]! = mm at hT hD ⊢
      simp [← hT, hT']
  · have hnx : sint.nat n = s.msgs.length := by rw [← Hbl, Hlen.1]; word
    have hfb : fb = s.msgs.any (fun m => m.type == go!"timeoutnow" && m.dst == s.name (sint.nat k)) := by
      rw [Hn.2.2, hnx, List.take_length]
    try wp_auto
    cases hf : fb
    · try wp_auto
      iapply HΦ
      unfold State.timeoutNow
      simp only [← hfb, hf, Bool.not_false, ↓reduceIte]
      simp only [succOwn]; ipureintro; trivial
    · try wp_auto
      wp_apply wp_clone p s $$ [Hs] as %q Hq
      · iexact Hs
      try wp_auto
      wp_apply wp_setStr g.Role' s.role k go!"candidate" $$ [HRole] as %u1 #Hu1
      · iframe HRole; ipureintro; rw [HWf.len_role]; exact hkn
      try wp_auto
      wp_apply wp_set_role q s u1 (setStr s.role (sint.Z k) go!"candidate") (by unfold setStr; rw [setAt_length, HWf.len_role]) $$ [Hq Hu1] as Hq
      · iframe Hq Hu1
      try wp_auto
      wp_apply wp_setBool g.Transfer' s.transfer k true $$ [HTransfer] as %u2 #Hu2
      · iframe HTransfer; ipureintro; rw [HWf.len_transfer]; exact hkn
      try wp_auto
      wp_apply wp_set_transfer q ({ s with role := setStr s.role (sint.Z k) go!"candidate" }) u2 (setBool s.transfer (sint.Z k) true) (by unfold setBool; rw [setAt_length, HWf.len_transfer]) $$ [Hq Hu2] as Hq
      · iframe Hq Hu2
      try wp_auto
      iapply HΦ
      unfold State.timeoutNow
      simp only [← hfb, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hk]
      simp only [succOwn]
      unfold candidate
      iframe Hq

end proof

end HraftCheck
end EtcdGrove
end Perennial

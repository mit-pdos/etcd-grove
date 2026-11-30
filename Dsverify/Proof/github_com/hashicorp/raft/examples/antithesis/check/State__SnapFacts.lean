/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.SnapFacts`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__SnapFacts
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Installable
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__term
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__index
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

theorem State.SnapFacts.wp_proof (wp_Installable : Installable.spec (GF := GF) (hG := hG))
    (wp_term : Req.term.spec (GF := GF) (hG := hG))
    (wp_index : Req.index.spec (GF := GF) (hG := hG)) :
    State.SnapFacts.spec (GF := GF) (hG := hG) := by
  intro p s n src qp q fs
  wp_start as ⟨#Hs, #Hq, %Hr⟩
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  iunfold factsRO at HMsgs
  icases HMsgs with ⟨%gs, #Hgs, #Hrel⟩
  ihave %Hlen := ownSlice_len $$ Hgs
  ihave %Hl := BigSepL2.bigSepL2_length $$ Hrel
  rw [snapFacts_eq] at Hr
  iapply wp_fupd
  wp_auto
  ihave #Hnil := ownSlice_nil (V := G.Fact) (GF := GF) (DFrac.own 1)
  ihave Hcap0 := ownSliceCap_nil (V := G.Fact) (GF := GF)
  ihave IH : iprop(∃ (i : w64) (y : G.Fact) (osl : GoSlice) (L : List G.Fact) (acc : List Fact),
      "i" ∷ i_ptr ↦ i ∗ "m" ∷ m_ptr ↦ y ∗ "out" ∷ out_ptr ↦ osl ∗ "Hout" ∷ osl ↦* L ∗
      "Hcap" ∷ ownSliceCap G.Fact osl (DFrac.own 1) ∗
      "#HL" ∷ ([∗list] g;x ∈ L;acc, factRO g x) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z g.Msgs'.len ∧
        (s.msgs.drop (sint.nat i)).foldlM (filterStep (snapFactsPred n src q)) acc = .ok fs⌝)
      $$ [i m out Hcap0]
  · iexists _, _, slice.nil, [], []
    iframe
    isplitr
    · iexact Hnil
    isplitr
    · iexact Hcap0
    isplitr
    · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2; iempintro
    ipureintro
    exact ⟨by word, by word, by rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero]; exact Hr⟩
  wp_for IH
  obtain ⟨hn0, hn1, hfold⟩ := Hn
  wp_if_destruct
  · have Hif : sint.Z i < sint.Z g.Msgs'.len := by simpa [intoVal_eq_iff] using Hif
    have Hlt : sint.nat i < gs.length := by rw [Hlen.1]; word
    have Hlt' : sint.nat i < s.msgs.length := Hl ▸ Hlt
    obtain ⟨y0, Hy⟩ : ∃ y, gs[sint.nat i]? = some y := ⟨_, List.getElem?_eq_getElem Hlt⟩
    obtain ⟨x', Hx'⟩ : ∃ x', s.msgs[sint.nat i]? = some x' := ⟨_, List.getElem?_eq_getElem Hlt'⟩
    have hdrop : s.msgs.drop (sint.nat i) = x' :: s.msgs.drop (sint.nat i + 1) := by
      rw [List.drop_eq_getElem_cons Hlt']; rw [List.getElem?_eq_getElem Hlt'] at Hx'; cases Hx'; rfl
    have hi1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
    rw [hdrop] at hfold
    obtain ⟨pre', hstep, hrest⟩ := foldlM_cons_ok hfold
    obtain ⟨b, Hb, hpre'⟩ := filterStep_ok hstep
    ihave #Hyx := BigSepL2.bigSepL2_lookup (Φ := fun _ g x => factRO (GF := GF) g x) Hy Hx' $$ Hrel
    ihave #Hyx0 := Hyx
    iunfold factRO at Hyx0
    icases Hyx0 with ⟨%Hyr, #Hye⟩
    ihave %Hyel := logRO_len _ _ $$ Hye
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z i ∧ sint.Z i < sint.Z g.Msgs'.len from ⟨hn0, Hif⟩))]
    wp_apply wp_load_slice_index g.Msgs' (sint.Z i) gs DFrac.discard y0 hn0 $$ [Hgs] as -
    · isplitr
      · iexact Hgs
      ipureintro; exact Hy
    try wp_auto
    wp_apply wp_Installable y0 x' $$ [Hyx]
    · iexact Hyx
    cases hI : installable x'
    · try wp_auto
      have hbv : b = false := by simp [snapFactsPred, hI] at Hb; first | exact Hb.symm | exact Hb | (cases b <;> simp_all)
      subst hbv
      simp only [Bool.false_eq_true, ite_false] at hpre'
      rw [hpre'] at hrest
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _, _, acc
      iframe
      isplitr
      · iexact HL
      ipureintro
      exact ⟨by word, by word, by rw [hi1]; exact hrest⟩
    try wp_auto
    wp_if_destruct
    rotate_left
    · have hS : (x'.src == src) = false := by rw [← Hyr.2.1]; simpa using Hif
      have hbv : b = false := by simp [snapFactsPred, hI, hS] at Hb; first | exact Hb.symm | exact Hb | (cases b <;> simp_all)
      subst hbv
      simp only [Bool.false_eq_true, ite_false] at hpre'
      rw [hpre'] at hrest
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _, _, acc
      iframe
      isplitr
      · iexact HL
      ipureintro
      exact ⟨by word, by word, by rw [hi1]; exact hrest⟩
    have hS : x'.src = y0.Src' := Hyr.2.1.symm
    try wp_auto
    wp_if_destruct
    rotate_left
    · have hD : (x'.dst == n) = false := by rw [← Hyr.2.2.1]; simpa using Hif
      have hbv : b = false := by simp [snapFactsPred, hI, hS, hD] at Hb; first | exact Hb.symm | exact Hb | (cases b <;> simp_all)
      subst hbv
      simp only [Bool.false_eq_true, ite_false] at hpre'
      rw [hpre'] at hrest
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _, _, acc
      iframe
      isplitr
      · iexact HL
      ipureintro
      exact ⟨by word, by word, by rw [hi1]; exact hrest⟩
    have hD : x'.dst = y0.Dst' := Hyr.2.2.1.symm
    cases hqt : q.term_ with
    | error _ => simp [snapFactsPred, andM, hI, hS, hD, hqt] at Hb
    | ok qt =>
    try wp_auto
    wp_apply wp_term qp q qt $$ [Hq] as %wt %Hwt
    · iframe Hq; ipureintro; exact hqt
    try wp_auto
    wp_if_destruct
    rotate_left
    · have hT : (x'.term == qt) = false := by rw [← Hyr.2.2.2.1, ← Hwt]; simp; intro h; apply Hif; word
      have hbv : b = false := by simp [snapFactsPred, hI, hS, hD, hqt, hT] at Hb; first | exact Hb.symm | exact Hb | (cases b <;> simp_all)
      subst hbv
      simp only [Bool.false_eq_true, ite_false] at hpre'
      rw [hpre'] at hrest
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _, _, acc
      iframe
      isplitr
      · iexact HL
      ipureintro
      exact ⟨by word, by word, by rw [hi1]; exact hrest⟩
    have hT : (x'.term == qt) = true := by rw [← Hyr.2.2.2.1, ← Hwt]; simp; try (first | rfl | (rw [Hif]))
    cases hqi : q.index_ with
    | error _ => simp [snapFactsPred, andM, hI, hS, hD, hqt, hT, hqi] at Hb
    | ok qi =>
    try wp_auto
    wp_apply wp_index qp q qi $$ [Hq] as %wi %Hwi
    · iframe Hq; ipureintro; exact hqi
    try wp_auto
    wp_if_destruct
    rotate_left
    · have hE : ((x'.entries.length : Int) == qi) = false := by rw [← Hyel, ← Hwi]; simp; intro h; apply Hif; word
      have hbv : b = false := by simp [snapFactsPred, hI, hS, hD, hqt, hT, hqi, hE] at Hb; first | exact Hb.symm | exact Hb | (cases b <;> simp_all)
      subst hbv
      simp only [Bool.false_eq_true, ite_false] at hpre'
      rw [hpre'] at hrest
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _, _, acc
      iframe
      isplitr
      · iexact HL
      ipureintro
      exact ⟨by word, by word, by rw [hi1]; exact hrest⟩
    have hE : ((x'.entries.length : Int) == qi) = true := by rw [← Hyel, ← Hwi]; simp; try (first | rfl | (rw [Hif]))
    try wp_auto
    wp_apply wp_index qp q qi $$ [Hq] as %wi2 %Hwi2
    · iframe Hq; ipureintro; exact hqi
    try wp_auto
    wp_if_destruct
    rotate_left
    · have hC : (x'.commit == qi) = false := by rw [← Hyr.2.2.2.2.2.2.2.2.1, ← Hwi2]; simp; intro h; apply Hif; word
      have hbv : b = false := by simp [snapFactsPred, hI, hS, hD, hqt, hT, hqi, hE, hC] at Hb; first | exact Hb.symm | exact Hb | (cases b <;> simp_all)
      subst hbv
      simp only [Bool.false_eq_true, ite_false] at hpre'
      rw [hpre'] at hrest
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _, _, acc
      iframe
      isplitr
      · iexact HL
      ipureintro
      exact ⟨by word, by word, by rw [hi1]; exact hrest⟩
    have hC : (x'.commit == qi) = true := by rw [← Hyr.2.2.2.2.2.2.2.2.1, ← Hwi2]; simp; try (first | rfl | (rw [Hif]))
    have hbv : b = true := by simp [snapFactsPred, hI, hS, hD, hqt, hT, hqi, hE, hC] at Hb; first | exact Hb.symm | exact Hb | (cases b <;> simp_all)
    subst hbv
    simp only [ite_true] at hpre'
    rw [hpre'] at hrest
    try wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    wp_apply wp_slice_append $$ [Hout Hcap Hsl1] as %s1 ⟨Hs1, Hcap1, -⟩
    · iframe
    try wp_auto
    wp_for_post
    iframe
    iexists _, _, _, _, acc ++ [x']
    iframe
    isplitr
    · iapply (BigSepL2.bigSepL2_app_wand (Φ := fun _ g x => factRO (GF := GF) g x)) $$ HL
      iapply (BigSepL2.bigSepL2_singleton (Φ := fun _ g x => factRO (GF := GF) g x)).2
      iexact Hyx
    ipureintro
    exact ⟨by word, by word, by rw [hi1]; exact hrest⟩
  · have hP : ¬ sint.Z i < sint.Z g.Msgs'.len := by intro h; apply Hif; simp [h]
    try wp_auto
    have h1 : sint.Z i = sint.Z g.Msgs'.len := by omega
    have hnx : sint.nat i = s.msgs.length := by
      rw [← Hl, Hlen.1, show sint.nat i = (sint.Z i).toNat from rfl, h1]
    rw [hnx, List.drop_length] at hfold
    simp at hfold; subst hfold
    imod ownSlice_persist $$ Hout with #Hout
    imodintro
    iapply HΦ
    iunfold factsRO
    iexists L
    iframe Hout
    iexact HL

end proof

end HraftCheck
end EtcdGrove
end Perennial

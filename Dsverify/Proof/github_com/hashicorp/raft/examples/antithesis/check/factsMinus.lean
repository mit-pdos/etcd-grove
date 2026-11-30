/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `factsMinus`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsMinus
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsHas
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsLaws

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

theorem factsMinus.wp_proof (wp_factsHas : factsHas.spec (GF := GF) (hG := hG)) :
    factsMinus.spec (GF := GF) (hG := hG) := by
  intro sl xs tl ys
  wp_start as ⟨#Hs, #Ht⟩
  ihave #Hs0 := Hs
  iunfold factsRO at Hs0
  icases Hs0 with ⟨%gs, #Hgs, #Hrel⟩
  ihave %Hlen := ownSlice_len $$ Hgs
  ihave %Hl := BigSepL2.bigSepL2_length $$ Hrel
  iapply wp_fupd
  wp_auto
  ihave #Hnil := ownSlice_nil (V := G.Fact) (GF := GF) (DFrac.own 1)
  ihave Hcap0 := ownSliceCap_nil (V := G.Fact) (GF := GF)
  ihave IH : iprop(∃ (n : w64) (y : G.Fact) (osl : GoSlice) (L : List G.Fact),
      "i" ∷ i_ptr ↦ n ∗ "f" ∷ f_ptr ↦ y ∗ "out" ∷ out_ptr ↦ osl ∗ "Hout" ∷ osl ↦* L ∗
      "Hcap" ∷ ownSliceCap G.Fact osl (DFrac.own 1) ∗
      "#HL" ∷ ([∗list] g;x ∈ L;((xs.take (sint.nat n)).filter (fun x => !factsHas ys x)), factRO g x) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z sl.len⌝)
      $$ [i f out Hcap0]
  · iexists _, _, slice.nil, []
    iframe
    isplitr
    · iexact Hnil
    isplitr
    · iexact Hcap0
    isplitr
    · rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.filter_nil]
      iapply (BigSepL2.bigSepL2_nil (Φ := fun _ g x => factRO (GF := GF) g x)).2
      iempintro
    ipureintro
    refine ⟨?_, ?_⟩
    · word
    · word
  wp_for IH
  obtain ⟨hn0, hn1⟩ := Hn
  wp_if_destruct
  · have Hlt : sint.nat n < gs.length := by rw [Hlen.1]; word
    have Hlt' : sint.nat n < xs.length := Hl ▸ Hlt
    obtain ⟨y0, Hy⟩ : ∃ y, gs[sint.nat n]? = some y := ⟨_, List.getElem?_eq_getElem Hlt⟩
    obtain ⟨x', Hx'⟩ : ∃ x', xs[sint.nat n]? = some x' := ⟨_, List.getElem?_eq_getElem Hlt'⟩
    ihave #Hyx := BigSepL2.bigSepL2_lookup (Φ := fun _ g x => factRO (GF := GF) g x) Hy Hx' $$ Hrel
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len from ⟨hn0, Hif⟩))]
    wp_apply wp_load_slice_index sl (sint.Z n) gs DFrac.discard y0 hn0 $$ [Hgs] as -
    · isplitr
      · iexact Hgs
      ipureintro; exact Hy
    try wp_auto
    wp_apply wp_factsHas tl ys y0 x' $$ [Ht Hyx]
    · iframe Ht Hyx
    have htake : xs.take (sint.nat (n + W64 1)) = xs.take (sint.nat n) ++ [x'] := by
      rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word, List.take_add_one, Hx']; simp
    cases hy : factsHas ys x'
    · try wp_auto
      wp_apply wp_slice_literal
      isplitr
      · ipureintro; rfl
      iintro %sl1 ⟨Hsl1, -⟩
      wp_apply wp_slice_append $$ [Hout Hcap Hsl1] as %s1 ⟨Hs1, Hcap1, -⟩
      · iframe
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _, _
      iframe
      isplitr
      · rw [htake, List.filter_append]
        simp only [List.filter_cons, List.filter_nil, hy, Bool.not_false, ite_true]
        iapply (BigSepL2.bigSepL2_app_wand (Φ := fun _ g x => factRO (GF := GF) g x)) $$ HL
        iapply (BigSepL2.bigSepL2_singleton (Φ := fun _ g x => factRO (GF := GF) g x)).2
        iexact Hyx
      ipureintro
      refine ⟨?_, ?_⟩
      · word
      · word
    · try wp_auto
      wp_for_post
      iframe
      iexists _, _, _, _
      iframe
      isplitr
      · rw [htake, List.filter_append]
        simp only [List.filter_cons, List.filter_nil, hy, Bool.not_true, Bool.false_eq_true, ite_false, List.append_nil]
        iexact HL
      ipureintro
      refine ⟨?_, ?_⟩
      · word
      · word
  · have h1 : sint.Z n = sint.Z sl.len := by omega
    have hnx : sint.nat n = xs.length := by
      rw [← Hl, Hlen.1, show sint.nat n = (sint.Z n).toNat from rfl, h1]
    rw [hnx, List.take_length]
    imod ownSlice_persist $$ Hout with #Hout
    imodintro
    iapply HΦ
    iunfold factsRO
    iexists L
    iframe Hout
    unfold HraftCheck.factsMinus
    iexact HL

end proof

end HraftCheck
end EtcdGrove
end Perennial

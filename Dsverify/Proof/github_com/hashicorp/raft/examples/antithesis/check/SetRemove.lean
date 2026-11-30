/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `SetRemove`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.SetRemove
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Set__Has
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

theorem SetRemove.wp_proof (wp_Has : Set.Has.spec (GF := GF) (hG := hG)) :
    SetRemove.spec (GF := GF) (hG := hG) := by
  intro sl xs x
  wp_start as ⟨#Hs, %Hb⟩
  ihave #Hxs := Hs
  iunfold strsRO at Hxs
  iapply wp_fupd
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hxs
  rw [github_com.hashicorp.raft.examples.antithesis.check.Set.TypeAssumptions.ptr_Has_unfold.method_unfold]
  try wp_auto
  wp_apply wp_Has sl xs x $$ [Hs]
  · iexact Hs
  unfold setRemove
  cases hh : SSet.has xs x
  · try wp_auto
    imodintro
    iapply HΦ
    simp only [Bool.not_false, ↓reduceIte]
    iexact Hs
  try wp_auto
  wp_apply (wp_slice_make3 (V := Str) (W64 0) sl.len ⟨by word, by word⟩) as %o ⟨Ho, Hocap, -⟩
  try wp_auto
  ihave IH : iprop(∃ (n : w64) (y : Str) (osl : GoSlice) (L : List Str),
      "i" ∷ i_ptr ↦ n ∗ "y" ∷ y_ptr ↦ y ∗ "out" ∷ out_ptr ↦ osl ∗ "Hout" ∷ osl ↦* L ∗
      "Hcap" ∷ ownSliceCap Str osl (DFrac.own 1) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z sl.len ∧
        L = (xs.take (sint.nat n)).filter (fun z => z != x)⌝)
      $$ [i y out Ho Hocap]
  · iexists _, _, _, _
    iframe
    ipureintro
    refine ⟨by word, by word, by rw [show sint.nat (W64 0) = 0 from rfl]; simp⟩
  wp_for IH
  obtain ⟨hn0, hn1, hnL⟩ := Hn
  wp_if_destruct
  · have Hlt : sint.nat n < xs.length := by rw [Hlen.1]; word
    obtain ⟨z, Hz⟩ : ∃ z, xs[sint.nat n]? = some z := ⟨_, List.getElem?_eq_getElem Hlt⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len from ⟨hn0, Hif⟩))]
    wp_apply wp_load_slice_index sl (sint.Z n) xs DFrac.discard z hn0 $$ [Hxs] as -
    · isplitr
      · iexact Hxs
      ipureintro; exact Hz
    try wp_auto
    have htake : xs.take (sint.nat (n + W64 1)) = xs.take (sint.nat n) ++ [z] := by
      rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word, List.take_add_one, Hz]; simp
    wp_if_destruct
    · -- `y == x`: skipped
      try wp_auto
      wp_for_post
      iframe
      iexists _, _, _, _
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [htake, List.filter_append, hnL]
      simp [Hif]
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
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [htake, List.filter_append, hnL]
      simp [Hif]
  · have h1 : sint.Z n = sint.Z sl.len := by omega
    have hnx : sint.nat n = xs.length := by
      rw [Hlen.1, show sint.nat n = (sint.Z n).toNat from rfl, h1]
    rw [hnx, List.take_length] at hnL
    imod ownSlice_persist $$ Hout with #Hout
    imodintro
    iapply HΦ
    iunfold strsRO
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [← hnL]
    iexact Hout

end proof

end HraftCheck
end EtcdGrove
end Perennial

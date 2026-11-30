/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `compareEntries`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.compareEntries
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.cmpInt
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.cmpStr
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

theorem compareEntries.wp_proof (wp_cmpInt : cmpInt.spec (GF := GF) (hG := hG))
    (wp_cmpStr : cmpStr.spec (GF := GF) (hG := hG)) :
    compareEntries.spec (GF := GF) (hG := hG) := by
  intro al a bl b
  wp_start as ⟨#Ha, #Hb⟩
  iunfold logRO at Ha Hb
  icases Ha with ⟨%es, #Hes, %Hae⟩
  icases Hb with ⟨%fs, #Hfs, %Hbf⟩
  ihave %Hel := ownSlice_len $$ Hes
  ihave %Hfl := ownSlice_len $$ Hfs
  have Hael := Hae.length_eq
  have Hbfl := Hbf.length_eq
  wp_auto
  wp_if_destruct
  · have hxy : es.length = fs.length := by rw [Hel.1, Hfl.1, Hif]
    have hab : a.length = b.length := by rw [← Hael, ← Hbfl, hxy]
    have h0 : compareEntries a b = compareEntriesAux (a.drop 0) (b.drop 0) := by
      unfold compareEntries; rw [if_neg (by omega)]; simp
    ihave IH : iprop(∃ (n kv : w64),
        "i" ∷ i_ptr ↦ n ∗ "k" ∷ k_ptr ↦ kv ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z al.len ∧
          compareEntries a b = compareEntriesAux (a.drop (sint.nat n)) (b.drop (sint.nat n))⌝)
        $$ [i k]
    · iexists _, _
      iframe
      ipureintro
      exact ⟨by word, by word, h0⟩
    wp_for IH
    obtain ⟨hn0, hn1, hnt⟩ := Hn
    wp_if_destruct
    · have Hlt : sint.nat n < es.length := by rw [Hel.1]; word
      have Hltf : sint.nat n < fs.length := hxy ▸ Hlt
      have Hla : sint.nat n < a.length := Hael ▸ Hlt
      have Hlb : sint.nat n < b.length := hab ▸ Hla
      obtain ⟨e, He⟩ : ∃ e, es[sint.nat n]? = some e := ⟨_, List.getElem?_eq_getElem Hlt⟩
      obtain ⟨f, Hf⟩ : ∃ f, fs[sint.nat n]? = some f := ⟨_, List.getElem?_eq_getElem Hltf⟩
      obtain ⟨x, Hx⟩ : ∃ x, a[sint.nat n]? = some x := ⟨_, List.getElem?_eq_getElem Hla⟩
      obtain ⟨y, Hy⟩ : ∃ y, b[sint.nat n]? = some y := ⟨_, List.getElem?_eq_getElem Hlb⟩
      have hx := forall₂_get? Hae He Hx
      have hy := forall₂_get? Hbf Hf Hy
      have Hif' : sint.Z n < sint.Z bl.len := by
        have : sint.nat n < fs.length := Hltf
        rw [Hfl.1] at this; word
      rw [compareEntriesAux_drop a b _ x y Hx Hy] at hnt
      icases ownSlice_elem_acc _ _ al _ es (by omega) He $$ Hes with ⟨He', -⟩
      icases typedPointsto_split _ _ _ $$ He' with Hef
      icases ownSlice_elem_acc _ _ bl _ fs (by omega) Hf $$ Hfs with ⟨Hf', -⟩
      icases typedPointsto_split _ _ _ $$ Hf' with Hff
      simp only [TypedPointsto.typedPointstoDef]
      iNamed Hef
      icases Hff with ⟨#fTerm, #fType, #fValue, -⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z al.len from ⟨hn0, Hif⟩))]
      wp_apply wp_load_slice_index al (sint.Z n) es DFrac.discard e hn0 $$ [Hes] as -
      · isplitr
        · iexact Hes
        ipureintro; exact He
      try wp_auto
      have hA : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z al.len := ⟨hn0, Hif⟩
      have hB : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z bl.len := ⟨hn0, Hif'⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hA)]
      try wp_auto
      rw [ite_eq_left_of_eq_true _ _ (eq_true hB)]
      try wp_auto
      wp_apply wp_cmpInt as %c1 %Hc1
      rw [hx.1, hy.1] at Hc1
      try wp_auto
      wp_if_destruct
      rotate_left
      · have hc : cmpInt x.term y.term ≠ 0 := by rw [← Hc1]; intro h; apply Hif; word
        try wp_auto
        wp_for_post
        try wp_auto
        iapply HΦ; ipureintro
        rw [hnt]; rw [if_pos hc]; exact Hc1
      have hc : cmpInt x.term y.term = 0 := by rw [← Hc1]; word
      try wp_auto
      rw [ite_eq_left_of_eq_true _ _ (eq_true hA)]
      try wp_auto
      rw [ite_eq_left_of_eq_true _ _ (eq_true hB)]
      try wp_auto
      wp_apply wp_cmpStr as %c2 %Hc2
      rw [hx.2.1, hy.2.1] at Hc2
      try wp_auto
      wp_if_destruct
      rotate_left
      · have hc2 : cmpStr x.type y.type ≠ 0 := by rw [← Hc2]; intro h; apply Hif; word
        try wp_auto
        wp_for_post
        try wp_auto
        iapply HΦ; ipureintro
        rw [hnt]; rw [if_neg (fun h => h hc), if_pos hc2]; exact Hc2
      have hc2 : cmpStr x.type y.type = 0 := by rw [← Hc2]; word
      try wp_auto
      rw [ite_eq_left_of_eq_true _ _ (eq_true hA)]
      try wp_auto
      rw [ite_eq_left_of_eq_true _ _ (eq_true hB)]
      try wp_auto
      wp_apply wp_cmpStr as %c3 %Hc3
      rw [hx.2.2, hy.2.2] at Hc3
      try wp_auto
      wp_if_destruct
      rotate_left
      · have hc3 : cmpStr x.value y.value ≠ 0 := by rw [← Hc3]; intro h; apply Hif; word
        try wp_auto
        wp_for_post
        try wp_auto
        iapply HΦ; ipureintro
        rw [hnt]; rw [if_neg (fun h => h hc), if_neg (fun h => h hc2), if_pos hc3]; exact Hc3
      have hc3 : cmpStr x.value y.value = 0 := by rw [← Hc3]; word
      try wp_auto
      wp_for_post
      iframe
      iexists _, _
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word, hnt]
      rw [if_neg (fun h => h hc), if_neg (fun h => h hc2), if_neg (fun h => h hc3)]
    · try wp_auto
      have hnx : sint.nat n = a.length := by rw [← Hael, Hel.1]; word
      rw [hnx, List.drop_length, hab, List.drop_length] at hnt
      iapply HΦ; ipureintro
      rw [hnt]; rfl
  · try wp_auto
    wp_apply wp_cmpInt as %c %Hc
    try wp_auto
    iapply HΦ; ipureintro
    have hne : a.length ≠ b.length := by
      intro h; apply Hif; rw [← Hael, ← Hbfl, Hel.1, Hfl.1] at h; word
    unfold compareEntries; rw [if_pos hne, Hc]
    have e1 : sint.Z al.len = (a.length : Int) := by rw [← Hael, Hel.1]; word
    have e2 : sint.Z bl.len = (b.length : Int) := by rw [← Hbfl, Hfl.1]; word
    rw [e1, e2]

end proof

end HraftCheck
end EtcdGrove
end Perennial

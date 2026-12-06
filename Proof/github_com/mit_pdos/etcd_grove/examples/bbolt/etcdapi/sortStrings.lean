/-
Lean-first (no Rocq counterpart).

The proof of `sortStrings`: an insertion sort. Before the `i`-th element the first `i` are
sorted; the inner loop moves the `i`-th element down: the list is `L ++ x :: R ++ T`, `L` and `R`
sorted, `x` and every element of `L` no later than every element of `R`, `x` at index `j`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.sortStrings
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

theorem toNat_pred (z : Int) (n : Nat) (h : z.toNat = n + 1) : (z - 1).toNat = n := by omega

theorem take_succ_sorted (L R T : List GoString) (x : GoString) (n : Nat)
    (hn : L.length + R.length = n) (hs : (L ++ x :: R).Pairwise strLe) :
    ((L ++ x :: (R ++ T)).take (n + 1)).Pairwise strLe := by
  rw [show L ++ x :: (R ++ T) = (L ++ x :: R) ++ T by simp,
    List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega)]
  exact hs

theorem len_shift (L0 R : List GoString) (b : GoString) (n : Nat)
    (h : (L0 ++ [b]).length + R.length = n) : L0.length + (b :: R).length = n := by
  simp at h ⊢; omega

theorem sortStrings.wp_proof : sortStrings.spec (GF := GF) (hG := hG) := by
  intro ks xs
  wp_start as Hks
  try wp_auto
  ihave HI : (∃ (i : w64) (ys : List GoString), "i" ∷ i_ptr ↦ i ∗ "Hks" ∷ ks ↦* ys ∗
      "%Hi" ∷ ⌜1 ≤ sint.Z i ∧ ys.Perm xs ∧ (ys.take (sint.nat i)).Pairwise strLe⌝ : IProp GF)
      $$ [i Hks]
  · iexists W64 1, xs
    iframe
    ipureintro
    refine ⟨by word, List.Perm.refl _, ?_⟩
    rw [show sint.nat (W64 1) = 1 from rfl]
    cases xs <;> simp
  wp_for HI
  ihave %Hl := ownSlice_len _ _ _ $$ Hks
  try wp_auto
  wp_if_destruct
  · try wp_auto
    have Hil : sint.nat i < ys.length := by word
    ihave HJ : (∃ (jv : w64) (zs L R T : List GoString) (x : GoString), "j" ∷ j_ptr ↦ jv ∗
        "Hks" ∷ ks ↦* zs ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z jv ∧ sint.Z jv ≤ sint.Z i ∧ zs = L ++ x :: (R ++ T) ∧
          L.length = sint.nat jv ∧ L.length + R.length = sint.nat i ∧ zs.Perm xs ∧
          L.Pairwise strLe ∧ R.Pairwise strLe ∧ (∀ a ∈ L, ∀ c ∈ R, strLe a c) ∧
          (∀ c ∈ R, strLe x c)⌝ : IProp GF) $$ [j Hks]
    · iexists i, ys, ys.take (sint.nat i), [], ys.drop (sint.nat i + 1), ys[sint.nat i]
      iframe
      ipureintro
      refine ⟨by word, Int.le_refl _, ?_, by simp; omega, by simp; omega, Hi.2.1, Hi.2.2, by simp,
        by simp, by simp⟩
      simp only [List.nil_append]
      rw [← List.drop_eq_getElem_cons Hil, List.take_append_drop]
    wp_for HJ
    ihave %Hl2 := ownSlice_len _ _ _ $$ Hks
    obtain ⟨Hj0, Hji, rfl, HLj, HLR, Hperm, HL, HR, HLRle, HxR⟩ := Hj
    try wp_auto
    wp_if_destruct
    · -- j > 0
      obtain ⟨L0, b, rfl⟩ : ∃ L0 b, L = L0 ++ [b] := by
        rcases List.eq_nil_or_concat L with h | ⟨L0, b, h⟩
        · exfalso; subst h
          have h0 : (sint.Z jv).toNat = 0 := by simpa using HLj.symm
          have h1 : sint.Z (W64 0) = 0 := rfl
          omega
        · exact ⟨L0, b, by rw [h, List.concat_eq_append]⟩
      have HL0 : L0.length + 1 = sint.nat jv := by simpa using HLj
      have Hlen : L0.length + 1 + 1 + R.length + T.length = sint.nat ks.len := by
        have := Hl2.1; simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
      rw [show L0 ++ [b] ++ x :: (R ++ T) = L0 ++ b :: x :: (R ++ T) by simp]
      have HL0' : (sint.Z jv).toNat = L0.length + 1 := HL0.symm
      have Hjm : sint.Z (jv - W64 1) = sint.Z jv - 1 := by
        have h1 : sint.Z (W64 0) = 0 := rfl
        word
      have Hjm' : (sint.Z (jv - W64 1)).toNat = L0.length := by rw [Hjm]; exact toNat_pred _ _ HL0'
      have Hza : (L0 ++ b :: x :: (R ++ T))[(sint.Z jv).toNat]? = some x := by
        rw [HL0']; simp
      have Hzb : (L0 ++ b :: x :: (R ++ T))[(sint.Z (jv - W64 1)).toNat]? = some b := by
        rw [Hjm']; simp
      have Hjlen : sint.Z jv < sint.Z ks.len := by word
      rw [ite_eq_left ⟨Hj0, Hjlen⟩]
      wp_apply wp_load_slice_index ks (sint.Z jv) _ (DFrac.own 1) x Hj0 $$ [$Hks] as Hks
      · ipureintro; exact Hza
      try wp_auto
      rw [ite_eq_left ⟨by word, by word⟩]
      wp_apply wp_load_slice_index ks (sint.Z (jv - W64 1)) _ (DFrac.own 1) b (by word) $$ [$Hks]
        as Hks
      · ipureintro; exact Hzb
      try wp_auto
      wp_if_destruct
      · -- swap
        have Hlt : go.GoStringLt x b := of_decide_eq_true (go.intoVal_inj Hif)
        rw [ite_eq_left ⟨Hj0, Hjlen⟩]
        try wp_auto
        rw [ite_eq_left ⟨by word, by word⟩]
        try wp_auto
        rw [ite_eq_left ⟨by word, by word⟩]
        wp_apply wp_load_slice_index ks (sint.Z (jv - W64 1)) _ (DFrac.own 1) b (by word) $$ [$Hks]
          as Hks
        · ipureintro; exact Hzb
        try wp_auto
        rw [ite_eq_left ⟨Hj0, Hjlen⟩]
        wp_apply wp_load_slice_index ks (sint.Z jv) _ (DFrac.own 1) x Hj0 $$ [$Hks] as Hks
        · ipureintro; exact Hza
        try wp_auto
        wp_apply wp_store_slice_index ks (sint.Z jv) _ b $$ [$Hks] as Hks
        · ipureintro; simp; omega
        try wp_auto
        wp_apply wp_store_slice_index ks (sint.Z (jv - W64 1)) _ x $$ [$Hks] as Hks
        · ipureintro; rw [Hjm]; simp; omega
        try wp_auto
        wp_for_post
        try wp_auto
        iframe
        obtain ⟨H1, H2, H3, H4⟩ := swap_step L0 R b x HL HR HLRle HxR Hlt
        iexists jv - W64 1, L0 ++ x :: b :: (R ++ T), L0, b :: R, T, x
        rw [HL0', Hjm', set_swap_adj L0 b x (R ++ T)]
        iframe
        ipureintro
        refine ⟨by rw [Hjm]; omega, by rw [Hjm]; omega, rfl, Hjm'.symm,
          len_shift L0 R b _ HLR, ?_, H1, H2, H3, H4⟩
        exact List.Perm.trans (List.Perm.append_left _ (List.Perm.swap b x _)) (by simpa using Hperm)
      · -- in place: the first i + 1 are sorted
        have Hbx : strLe b x := fun h => Hif (by rw [decide_eq_true h])
        simp only [decide_eq_false Hbx, Bool.false_eq_true, ↓reduceIte]
        wp_for_post
        iframe
        iexists i + W64 1, L0 ++ b :: x :: (R ++ T)
        iframe
        ipureintro
        refine ⟨by word, by simpa using Hperm, ?_⟩
        rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word,
          show L0 ++ b :: x :: (R ++ T) = (L0 ++ [b]) ++ x :: (R ++ T) by simp]
        exact take_succ_sorted _ R T x _ HLR
          (sorted_insert_done _ R x HL HR HLRle HxR (le_last_all L0 b x HL Hbx))
    · -- j = 0: done
      have HL0 : L = [] := by
        apply List.eq_nil_of_length_eq_zero; rw [HLj]; word
      subst HL0
      wp_for_post
      iframe
      iexists i + W64 1, [] ++ x :: (R ++ T)
      iframe
      ipureintro
      refine ⟨by word, Hperm, ?_⟩
      rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word]
      exact take_succ_sorted [] R T x _ HLR (sorted_insert_done [] R x HL HR HLRle HxR (by simp))
  · try wp_auto
    iapply HΦ
    iframe
    ipureintro
    refine ⟨Hi.2.1, ?_⟩
    have := Hi.2.2
    rwa [List.take_of_length_le (by word)] at this

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial

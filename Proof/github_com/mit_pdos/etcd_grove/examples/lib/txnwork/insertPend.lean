/-
Lean-first (no Rocq counterpart).

The proof of `insertPend`: the loop finds `pendIdx` (`pendIdx_eq`), then the two subslices and
`in` are appended.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.insertPend
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpInput
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.StepLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem insertPend.wp_proof (wp_cmpInput : cmpInput.spec (GF := GF) (hG := hG)) :
    insertPend.spec (GF := GF) (hG := hG) := by
  intro sl xs ms x xm
  wp_start as ⟨#Hs, #Hb, #Hx, %Hn⟩
  ihave %Hl := ownSlice_len $$ Hs
  ihave %Hlen := BigSepL2.bigSepL2_length $$ Hb
  ihave %Hwf := ownSlice_wf $$ Hs
  wp_auto
  irename : (in_ptr ↦ x : IProp GF) => Hin
  ihave HI : (∃ (j : w64), "i" ∷ i_ptr ↦ j ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len ∧
        ∀ p ∈ ms.take (sint.nat j), cmpInO p xm = .lt⌝ : IProp GF) $$ [i]
  · iexists W64 0
    iframe
    ipureintro; refine ⟨by word, by word, ?_⟩
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero]
    nofun
  wp_for HI
  obtain ⟨Hj0, Hj1, Hjlt⟩ := Hj
  wp_if_destruct
  · -- `i < len(pend)`: compare `pend[i]` with `in`
    list_elem xs (sint.nat j) as a
    list_elem ms (sint.nat j) as am
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hj0, Hif⟩)]
    wp_apply wp_load_slice_index sl (sint.Z j) xs _ a Hj0 $$ [Hs] as -
    · isplit
      · iexact Hs
      · ipureintro; exact Ha_lookup
    ihave #Ha := BigSepL2.bigSepL2_lookup (Φ := fun _ c' g' => inOwn (GF := GF) c' g')
      Ha_lookup Ham_lookup $$ Hb
    wp_apply wp_cmpInput a x am xm $$ [$Ha $Hx]
    wp_if_destruct
    · have hc : cmpInO am xm = .lt := (ordW_neg _).1 (by simpa using go.intoVal_inj Hif)
      wp_for_post
      iframe
      iexists j + W64 1
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, Ham_lookup]
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact Hjlt p hp
      · simp only [Option.toList_some, List.mem_singleton] at hp; subst hp; exact hc
    · have hc : cmpInO am xm ≠ .lt := fun h => Hif (by rw [decide_eq_true (by simpa using (ordW_neg _).2 h)])
      have hk : pendIdx ms xm = sint.nat j := pendIdx_eq ms xm _ (by word) Hjlt
        (Or.inr ⟨by word, by rw [(List.getElem_eq_iff _).2 Ham_lookup]; exact hc⟩)
      rw [decide_eq_false (fun h => hc ((ordW_neg _).1 (by simpa using h)))]
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      wp_apply wp_slice_make3 (V := Input) (W64 0) (sl.len + W64 1) ⟨by word, by word⟩
        as %o0 ⟨Ho, Hocap, -⟩
      rw [List.replicate_zero]
      icases (ownSlice_slice j j sl DFrac.discard xs ⟨Hj0, by word, Hj1⟩).1 $$ Hs
        with ⟨#H1, -, #H3⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, Hj0, by word⟩)]
      wp_apply wp_slice_append $$ [$Ho $Hocap] as %o1 ⟨Ho, Hocap, -⟩
      · iexact H1
      wp_auto
      wp_apply wp_slice_literal (l := [x])
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hl1, _⟩
      wp_apply wp_slice_append $$ [$Ho $Hocap $Hl1] as %o2 ⟨Ho, Hocap, -⟩
      ipersist Ho
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hj0, Hj1, by word⟩)]
      wp_apply wp_slice_append_persistent o2 _ (slice.slice sl Input j sl.len) _ DFrac.discard
        $$ [$Ho $Hocap $H3] as %o3 ⟨#Ho, Hocap, -⟩
      iapply HΦ
      iexists xs.take (sint.nat j) ++ x :: xs.drop (sint.nat j)
      isplit
      · rw [show xs.take (sint.nat j) ++ x :: xs.drop (sint.nat j) =
            [] ++ xs.take (sint.nat j) ++ [x] ++ xs.drop (sint.nat j) by simp]
        iexact Ho
      ihave Hb2 : [∗list] a;m ∈ xs.take (sint.nat j) ++ xs.drop (sint.nat j);
          ms.take (sint.nat j) ++ ms.drop (sint.nat j), inOwn a m $$ [Hb]
      · rw [List.take_append_drop, List.take_append_drop]; iexact Hb
      icases (BigSepL2.bigSepL2_append (Or.inl (by simp [Hlen]))).1 $$ Hb2 with ⟨Hb1, Hb3⟩
      unfold insertPendL
      rw [hk]
      iapply (BigSepL2.bigSepL2_append (Or.inl (by simp [Hlen]))).2
      isplitl [Hb1]
      · iexact Hb1
      · iapply (BigSepL2.bigSepL2_cons (PROP := IProp GF)).2
        isplit
        · iexact Hx
        · iexact Hb3

  · -- the end of `pend`
    have hk : pendIdx ms xm = sint.nat j := pendIdx_eq ms xm _ (by word) Hjlt (Or.inl (by word))
    wp_apply wp_slice_make3 (V := Input) (W64 0) (sl.len + W64 1) ⟨by word, by word⟩
      as %o0 ⟨Ho, Hocap, -⟩
    rw [List.replicate_zero]
    icases (ownSlice_slice j j sl DFrac.discard xs ⟨Hj0, by word, Hj1⟩).1 $$ Hs
      with ⟨#H1, -, #H3⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, Hj0, by word⟩)]
    wp_apply wp_slice_append $$ [$Ho $Hocap] as %o1 ⟨Ho, Hocap, -⟩
    · iexact H1
    wp_auto
    wp_apply wp_slice_literal (l := [x])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hl1, _⟩
    wp_apply wp_slice_append $$ [$Ho $Hocap $Hl1] as %o2 ⟨Ho, Hocap, -⟩
    ipersist Ho
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hj0, Hj1, by word⟩)]
    wp_apply wp_slice_append_persistent o2 _ (slice.slice sl Input j sl.len) _ DFrac.discard
      $$ [$Ho $Hocap $H3] as %o3 ⟨#Ho, Hocap, -⟩
    iapply HΦ
    iexists xs.take (sint.nat j) ++ x :: xs.drop (sint.nat j)
    isplit
    · rw [show xs.take (sint.nat j) ++ x :: xs.drop (sint.nat j) =
          [] ++ xs.take (sint.nat j) ++ [x] ++ xs.drop (sint.nat j) by simp]
      iexact Ho
    ihave Hb2 : [∗list] a;m ∈ xs.take (sint.nat j) ++ xs.drop (sint.nat j);
        ms.take (sint.nat j) ++ ms.drop (sint.nat j), inOwn a m $$ [Hb]
    · rw [List.take_append_drop, List.take_append_drop]; iexact Hb
    icases (BigSepL2.bigSepL2_append (Or.inl (by simp [Hlen]))).1 $$ Hb2 with ⟨Hb1, Hb3⟩
    unfold insertPendL
    rw [hk]
    iapply (BigSepL2.bigSepL2_append (Or.inl (by simp [Hlen]))).2
    isplitl [Hb1]
    · iexact Hb1
    · iapply (BigSepL2.bigSepL2_cons (PROP := IProp GF)).2
      isplit
      · iexact Hx
      · iexact Hb3

end proof

end etcd_txnlin
end EtcdGrove
end Perennial

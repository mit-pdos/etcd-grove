/-
Lean-first (no Rocq counterpart).

The proof of `without`: the loop's invariant is that `out` and `found` are `withoutL` of the values
before the index (`withoutL_snoc`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.without

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]

theorem without.wp_proof : without.spec (GF := GF) (hG := hG) := by
  intro xs l dq v
  wp_start as Hs
  ihave %Hl := ownSlice_len $$ Hs
  wp_auto
  wp_apply wp_slice_make3 (V := GoString) (W64 0) xs.len ⟨by word, by word⟩
    as %o0 ⟨Ho, Hocap, -⟩
  rw [List.replicate_zero]
  ihave HI : (∃ (j : w64) (x0 : GoString) (o : GoSlice),
      "i" ∷ i_ptr ↦ j ∗ "x" ∷ x_ptr ↦ x0 ∗ "out" ∷ out_ptr ↦ o ∗
      "found" ∷ found_ptr ↦ (withoutL v (l.take (sint.nat j))).2 ∗
      "Ho" ∷ o ↦* (withoutL v (l.take (sint.nat j))).1 ∗
      "Hocap" ∷ ownSliceCap GoString o (DFrac.own 1) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z xs.len⌝ : IProp GF) $$ [i x out found Ho Hocap]
  · iexists W64 0, _, o0
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero]
    simp only [withoutL]
    iframe
    ipureintro; word
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z xs.len := ⟨Hj.1, Hif⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem l (sint.nat j) as y
    wp_apply wp_load_slice_index xs (sint.Z j) l dq y Hj.1 $$ [Hs] as Hs
    · iframe; ipureintro; exact Hy_lookup
    have Htake : l.take (sint.nat (j + W64 1)) = l.take (sint.nat j) ++ [y] := by
      rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, Hy_lookup]
      rfl
    have Hw := withoutL_snoc v (l.take (sint.nat j)) y
    rw [← Htake] at Hw
    generalize withoutL v (l.take (sint.nat j)) = w at Hw ⊢
    obtain ⟨wl, wf⟩ := w
    simp only at Hw ⊢
    cases wf
    · wp_auto
      wp_if_destruct
      · -- the first `v`: dropped
        wp_for_post
        iframe
        iexists j + W64 1, _, o
        simp only [Bool.false_eq_true, if_false, Hif, if_true] at Hw
        rw [Hw]
        iframe
        ipureintro; word
      · wp_apply wp_slice_literal (l := [y])
        isplitr
        · ipureintro; rfl
        iintro %lsl ⟨Hl1, _⟩
        wp_apply wp_slice_append $$ [$Ho $Hocap $Hl1] as %o' ⟨Ho, Hocap, -⟩
        wp_for_post
        iframe
        iexists j + W64 1, _, o'
        simp only [Bool.false_eq_true, if_false, Hif] at Hw
        rw [Hw]
        iframe
        ipureintro; word
    · wp_auto
      wp_apply wp_slice_literal (l := [y])
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hl1, _⟩
      wp_apply wp_slice_append $$ [$Ho $Hocap $Hl1] as %o' ⟨Ho, Hocap, -⟩
      wp_for_post
      iframe
      iexists j + W64 1, _, o'
      simp only [if_true] at Hw
      rw [Hw]
      iframe
      ipureintro; word
  · have hall : l.take (sint.nat j) = l := List.take_of_length_le (by word)
    rw [hall]
    iapply HΦ
    iframe
    ipureintro; trivial

end proof

end leasetiming
end EtcdGrove
end Perennial

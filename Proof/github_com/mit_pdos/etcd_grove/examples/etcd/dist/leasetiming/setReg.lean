/-
Lean-first (no Rocq counterpart).

The proof of `setReg`: the loop's invariant is that `out` is the registers before the index, those of
`r`'s key replaced by `r`, and `found` whether there was one.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.setReg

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

theorem setReg.wp_proof : setReg.spec (GF := GF) (hG := hG) := by
  intro sl rs dq r
  wp_start as ⟨Hs, %Hb⟩
  ihave %Hl := ownSlice_len $$ Hs
  wp_auto
  wp_apply wp_slice_make3 (V := reg) (W64 0) (sl.len + W64 1) ⟨by word, by word⟩
    as %o0 ⟨Ho, Hocap, -⟩
  rw [List.replicate_zero]
  ihave HI : (∃ (j : w64) (x0 : reg) (o : GoSlice),
      "i" ∷ i_ptr ↦ j ∗ "x" ∷ x_ptr ↦ x0 ∗ "out" ∷ out_ptr ↦ o ∗
      "found" ∷ found_ptr ↦ (rs.take (sint.nat j)).any (fun x => decide (x.key' = r.key')) ∗
      "Ho" ∷ o ↦* (rs.take (sint.nat j)).map (fun x => if x.key' = r.key' then r else x) ∗
      "Hocap" ∷ ownSliceCap reg o (DFrac.own 1) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len⌝ : IProp GF) $$ [i x out found Ho Hocap]
  · iexists W64 0, _, o0
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.map_nil, List.any_nil]
    iframe
    ipureintro; word
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len := ⟨Hj.1, Hif⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem rs (sint.nat j) as y
    wp_apply wp_load_slice_index sl (sint.Z j) rs dq y Hj.1 $$ [Hs] as Hs
    · iframe; ipureintro; exact Hy_lookup
    have Htake : rs.take (sint.nat (j + W64 1)) = rs.take (sint.nat j) ++ [y] := by
      rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, Hy_lookup]
      rfl
    wp_if_destruct
    · -- `x.key == r.key`: replaced
      wp_apply wp_slice_literal (l := [r])
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hl1, _⟩
      wp_apply wp_slice_append $$ [$Ho $Hocap $Hl1] as %o' ⟨Ho, Hocap, -⟩
      wp_for_post
      iframe
      iexists j + W64 1, _, o'
      rw [Htake, List.map_append, List.any_append]
      simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, Hif, if_true,
        decide_true, Bool.or_true, Bool.true_or]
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
      rw [Htake, List.map_append, List.any_append]
      simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, Hif, if_false,
        decide_false, Bool.or_false]
      iframe
      ipureintro; word
  · -- the end
    have hall : rs.take (sint.nat j) = rs := List.take_of_length_le (by word)
    rw [hall]
    unfold setRegL
    cases hf : rs.any (fun x => decide (x.key' = r.key'))
    · wp_auto
      wp_apply wp_slice_literal (l := [r])
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hl1, _⟩
      wp_apply wp_slice_append $$ [$Ho $Hocap $Hl1] as %o' ⟨Ho, Hocap, -⟩
      iapply HΦ
      simp only [Bool.false_eq_true, if_false]
      iframe
    · wp_auto
      iapply HΦ
      simp only [if_true, List.append_nil]
      iframe

end proof

end leasetiming
end EtcdGrove
end Perennial

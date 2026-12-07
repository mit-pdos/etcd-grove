/-
Lean-first (no Rocq counterpart).

The proof of `delRange`: the loop's invariant is `delRangeL` of the entries before the index.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.delRange
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.inRange

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem delRange.wp_proof (wp_inRange : inRange.spec (GF := GF) (hG := hG)) :
    delRange.spec (GF := GF) (hG := hG) := by
  intro sl es dq key e
  wp_start as Hs
  ihave %Hl := ownSlice_len $$ Hs
  wp_auto
  wp_apply wp_slice_make3 (V := entry) (W64 0) sl.len (by constructor <;> word)
    as %o0 ⟨Ho, Hocap, -⟩
  ihave Hocap := ownSliceCapZero_ownSliceCap $$ Hocap
  rw [List.replicate_zero]
  irename : (end_ptr ↦ e : IProp GF) => Hend
  ihave HI : (∃ (i : w64) (e0 : entry) (o : GoSlice) (n : w64),
      "i" ∷ i_ptr ↦ i ∗ "e" ∷ e_ptr ↦ e0 ∗ "out" ∷ out_ptr ↦ o ∗ "n" ∷ n_ptr ↦ n ∗
      "Hs" ∷ sl ↦*{dq} es ∗ "Ho" ∷ o ↦* (delRangeL (es.take (sint.nat i)) key e).1 ∗
      "Hocap" ∷ ownSliceCap entry o (DFrac.own 1) ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z sl.len ∧
        n = (delRangeL (es.take (sint.nat i)) key e).2⌝ : IProp GF) $$ [i e out n Hs Ho Hocap]
  · iexists W64 0, _, o0, W64 0
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero]
    iframe
    ipureintro
    have h2 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z sl.len := by constructor <;> word
    exact ⟨h2.1, h2.2, rfl⟩
  wp_for HI
  wp_if_destruct
  · have Hb' : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sl.len := ⟨Hi.1, Hif⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    list_elem es (sint.nat i) as x
    wp_apply wp_load_slice_index sl (sint.Z i) es dq x Hi.1 $$ [Hs] as Hs
    · iframe; ipureintro; exact Hx_lookup
    wp_apply wp_inRange
    have h1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
    have h2 : 0 ≤ sint.Z (i + W64 1) ∧ sint.Z (i + W64 1) ≤ sint.Z sl.len := by
      constructor <;> word
    have hlen : (List.filter (fun y => inRangeL y.key' key e) (es.take (sint.nat i))).length ≤ sint.nat i := by
      have := List.length_filter_le (fun y => inRangeL y.key' key e) (es.take (sint.nat i))
      have := List.length_take_le (sint.nat i) es
      omega
    cases Hr : inRangeL x.key' key e
    · wp_auto
      wp_apply wp_slice_literal (l := [x])
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hl1, _⟩
      wp_apply wp_slice_append $$ [$Ho $Hocap $Hl1] as %o' ⟨Ho, Hocap, -⟩
      wp_for_post
      iframe
      iexists i + W64 1, _, o', n
      rw [h1, List.take_add_one, Hx_lookup]
      simp only [delRangeL, Option.toList_some, List.filter_append, List.filter_cons, Hr,
        Bool.not_false, ↓reduceIte, List.filter_nil, Bool.false_eq_true] at Hi ⊢
      iframe
      ipureintro
      exact ⟨h2.1, h2.2, by simpa using Hi.2.2⟩
    · wp_auto
      wp_for_post
      iframe
      iexists i + W64 1, _, o, n + W64 1
      rw [h1, List.take_add_one, Hx_lookup]
      simp only [delRangeL, Option.toList_some, List.filter_append, List.filter_cons, Hr,
        Bool.not_true, ↓reduceIte, List.filter_nil, Bool.false_eq_true, List.append_nil] at Hi ⊢
      iframe
      ipureintro
      refine ⟨h2.1, h2.2, ?_⟩
      rw [Hi.2.2, List.length_append, List.length_singleton]
      word
  · have hle : es.length ≤ sint.nat i := by word
    have : es.take (sint.nat i) = es := List.take_of_length_le hle
    rw [this] at Hi ⊢
    iapply HΦ
    iframe
    ipureintro; exact Hi.2.2

end proof

end etcd_txnlin
end EtcdGrove
end Perennial

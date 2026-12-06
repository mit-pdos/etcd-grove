/-
Lean-first (no Rocq counterpart).

The proof of `keyName`: the loop writes the four digits, last first.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.keyName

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

theorem keyName.wp_proof : keyName.spec (GF := GF) (hG := hG) := by
  intro i
  wp_start
  wp_auto
  wp_apply wp_slice_literal (V := w8) [W8 107, W8 48, W8 48, W8 48, W8 48]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  simp only [go.arrayLiteralSize, List.foldl, Int.reduceAdd]
  wp_auto
  ihave HI : (∃ (j ic : w64),
      "i" ∷ i_ptr ↦ ic ∗ "j" ∷ j_ptr ↦ j ∗ "d" ∷ d_ptr ↦ slice.mk sl (W64 5) (W64 5) ∗
      "Hsl" ∷ slice.mk sl (W64 5) (W64 5) ↦* (W8 107 :: (List.replicate (sint.nat j) (W8 48) ++
         ((List.range (4 - sint.nat j)).reverse.map fun k => W8 (48 + (uint.nat i / 10 ^ k % 10 : Nat))))) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ 4 ∧ uint.nat ic = uint.nat i / 10 ^ (4 - sint.nat j)⌝ : IProp GF)
      $$ [i j d Hsl]
  · iexists W64 4, i
    iframe
    ipureintro
    have h0 : 0 ≤ sint.Z (W64 4) ∧ sint.Z (W64 4) ≤ 4 := by constructor <;> word
    refine ⟨h0.1, h0.2, ?_⟩
    simp
  wp_for HI
  wp_if_destruct
  · have hb5 : sint.Z j < sint.Z (W64 5) := by word
    have hb : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z (W64 5) := ⟨Hj.1, hb5⟩
    simp only [hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index $$ [$Hsl] as Hsl
    · ipureintro
      simp only [List.length_cons, List.length_append, List.length_replicate, List.length_map,
        List.length_reverse, List.length_range]
      word
    wp_for_post
    iframe
    iexists j - W64 1, ic / W64 10
    iframe
    have hm0 : sint.nat j = (sint.nat j - 1) + 1 := by word
    obtain ⟨m, hm⟩ : ∃ m, sint.nat j = m + 1 := ⟨sint.nat j - 1, hm0⟩
    have hm' : sint.nat (j - W64 1) = m := by word
    have h4 : 4 - m = (4 - (m + 1)) + 1 := by word
    have hset : ∀ (X : List w8) (v : w8), (W8 107 :: (List.replicate (m + 1) (W8 48) ++ X)).set (m + 1) v =
        W8 107 :: (List.replicate m (W8 48) ++ v :: X) := by
      intro X v
      rw [List.set_cons_succ, List.replicate_succ', List.append_assoc, List.singleton_append,
        List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self, List.set_cons_zero]
    have hv : W8 (uint.Z (W64 48 + ic % W64 10)) = W8 (48 + ((uint.nat i / 10 ^ (4 - (m + 1)) % 10 : Nat) : Int)) := by
      congr 1
      rw [← hm, ← Hj.2.2]
      word
    have hz : (sint.Z j).toNat = m + 1 := hm
    rw [hz, hm, hm', hset, hv, h4, List.range_succ, List.reverse_append, List.map_append]
    isplitl
    · simp only [List.reverse_singleton, List.map_singleton, List.singleton_append]
      iexact Hsl
    ipureintro
    have hj1 : 0 ≤ sint.Z (j - W64 1) := by word
    have hj2 : sint.Z (j - W64 1) ≤ 4 := by word
    refine ⟨hj1, hj2, ?_⟩
    have : uint.nat (ic / W64 10) = uint.nat ic / 10 := by word
    rw [this, Hj.2.2, hm, Nat.pow_succ, Nat.div_div_eq_div_mul]
  · have hj0 : sint.nat j = 0 := by word
    rw [hj0]
    wp_apply wp_bytes_to_string $$ [$Hsl] as Hsl
    have hk : (W8 107 :: (List.replicate 0 (W8 48) ++ List.map (fun k => W8 (48 + ((uint.nat i / 10 ^ k % 10 : Nat) : Int)))
        (List.range (4 - 0)).reverse)) = keyNameL (uint.nat i) := by
      simp [keyNameL, List.range_succ]
    rw [hk]
    iapply HΦ
    ipureintro; trivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial

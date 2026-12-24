module

public import Spec.encoding.hex.Encode

@[expose] public section

noncomputable section

namespace Perennial.encoding.hex

open Iris Iris.BI Iris.ProofMode

private theorem digit (x : w8) (hx : x.toNat < 16) :
    (if 0 ≤ sint.Z (W64 (uint.Z x)) then (go!"0123456789abcdef")[sint.nat (W64 (uint.Z x))]?
      else none) = some ((go!"0123456789abcdef").getD x.toNat 0) := by
  have hi : x.toNat < (go!"0123456789abcdef").length := hx
  have h0 : 0 ≤ sint.Z (W64 (uint.Z x)) := by word
  have h : sint.nat (W64 (uint.Z x)) = x.toNat := by word
  rw [ite_eq_left h0, h, List.getD, List.getElem?_eq_getElem hi]
  rfl

private theorem high (x : w8) : (x >>> (4 : Nat)).toNat < 16 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hx : x.toNat < 256 := x.isLt
  omega

private theorem low (x : w8) : (x &&& W8 15).toNat < 16 := by
  rw [BitVec.toNat_and, show (W8 15).toNat = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem setPair (pre rest : List w8) (n : Nat) (hn : pre.length = n)
    (x y : w8) (h : 2 ≤ rest.length) :
    ((pre ++ rest).set n x).set (n+1) y = pre ++ [x, y] ++ rest.drop 2 := by
  subst hn
  match rest, h with
  | _ :: _ :: _, _ => simp [List.set_append_right]


variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.hex.Assumptions]

theorem Encode.wp_proof : Encode.spec (GF := GF) := by
  intro dst src out d dq hout
  wp_start as ⟨Hdst, Hsrc⟩
  ihave %Hsl := ownSlice_len _ _ _ $$ Hsrc
  ihave %Hdl := ownSlice_len _ _ _ $$ Hdst
  wp_auto
  ihave HI : (∃ (k : Nat) (b : w8),
      "i" ∷ i_ptr ↦ W64 k ∗ "j" ∷ j_ptr ↦ W64 (2 * (k : Int)) ∗ "v" ∷ v_ptr ↦ b ∗
      "Hsrc" ∷ src ↦*{dq} d ∗ "Hdst" ∷ dst ↦* (encoded (d.take k) ++ out.drop (2*k)) ∗
      "%Hk" ∷ ⌜k ≤ d.length⌝ : IProp GF) $$ [i j v Hsrc Hdst]
  · iexists 0, _
    simp only [List.take_zero, Nat.mul_zero, List.drop_zero, encoded, List.flatMap_nil, List.nil_append]
    iframe
    ipureintro; omega
  wp_for HI
  wp_if_destruct
  · have hk : k < d.length := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    have hlt : sint.Z (W64 (k : Int)) < sint.Z src.len := by word
    try wp_auto
    simp only [h0, hlt, and_self, ↓reduceIte]
    obtain ⟨x, hx⟩ : ∃ x, d[k]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index src _ d dq x h0) $$ [Hsrc] as Hsrc
    · iframe; ipureintro; rw [show (sint.Z (W64 (k : Int))).toNat = k by word]; exact hx
    have hd0 : 0 ≤ sint.Z (W64 (2 * (k : Int))) ∧
        sint.Z (W64 (2 * (k : Int))) < sint.Z dst.len := by word
    have hd1 : 0 ≤ sint.Z (W64 (2 * (k : Int)) + W64 1) ∧
        sint.Z (W64 (2 * (k : Int)) + W64 1) < sint.Z dst.len := by word
    have hpre : (encoded (d.take k)).length = 2*k := by
      rw [length_encoded,List.length_take,Nat.min_eq_left Hk]
    rw [show x >>> W64 4 = x >>> (4 : Nat) from rfl, digit _ (high x)]
    wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true hd0)]
    wp_apply (wp_store_slice_index dst _ _ _) $$ [Hdst]
    · iframe; ipureintro; refine ⟨hd0.1, ?_⟩; rw [List.length_append, hpre, List.length_drop]; word
    iintro Hdst
    rw [show (sint.Z (W64 (2 * (k : Int)))).toNat = 2*k by word]
    try wp_auto
    rw [digit _ (low x)]
    wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true hd1)]
    wp_apply (wp_store_slice_index dst _ _ _) $$ [Hdst]
    · iframe; ipureintro; refine ⟨hd1.1, ?_⟩
      rw [List.length_set, List.length_append, hpre, List.length_drop]; word
    iintro Hdst
    rw [show (sint.Z (W64 (2 * (k : Int)) + W64 1)).toNat = 2*k+1 by word]
    try wp_auto
    wp_for_post
    iframe
    iexists k+1, x
    rw [show W64 (k : Int) + W64 1 = W64 ((k+1 : Nat) : Int) by word,
      show W64 (2 * (k : Int)) + W64 2 = W64 (2 * ((k+1 : Nat) : Int)) by word]
    rw [setPair _ _ _ hpre _ _ (by rw [List.length_drop]; omega),
      List.take_add_one, hx, List.drop_drop, show 2*(k+1) = 2*k+2 by omega]
    simp only [encoded, Option.toList_some, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    iframe
    ipureintro; exact hk
  · have he : k = d.length := by word
    rw [he,List.take_length,List.drop_eq_nil_of_le (by omega),List.append_nil]
    iapply HΦ
    iframe

end Perennial.encoding.hex

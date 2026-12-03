/-
`regexp`'s `init` (`regexp.go`: `for _, b := range []byte(`\.+*?()|[]{}^$`) { specialBytes[b%16] |=
1 << (b / 16) }`; env80, 2026-12-02, #80 + binarylog (d): grpc's `internal/binarylog` imports `regexp`).
Its spec keeps only that `specialBytes` is still owned (its contents are not described: `regexp`'s fact is
`True`): every index `b % 16` is below 16, so no step panics. Used by the package's generated initializer
(etc/gen-init.py's `initfn_apply`), as zerolog's `internal/json` `init` (`InitLoop.lean`).
-/
module

public import GeneratedProof.regexp
public import Perennial.Proof.ProofPrelude
public import Perennial.Golang.Theory

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : _root_.Perennial.regexp.Assumptions]

/-- A store of the `i`-th entry of a byte array. -/
theorem regexp.wp_store_arrW8 (l : Loc) (n : Int) (a : GoArray w8 n) (i : Int) (v : w8)
    (hi : 0 ≤ i ∧ i < n) :
    {{ (l ↦ a : IProp GF) }}
      (App (Val (GoInstruction (GoStore go.byte))) (Val (PairV #(arrayIndexRef w8 i l) #v)))
    {{ RET #(); l ↦ (array.mk n (a.arr.set i.toNat v) : GoArray w8 n) }} := by
  iintro %Φ Ha HΦ
  obtain ⟨arr⟩ := a
  icases array_len _ _ _ _ $$ Ha with %Hlen
  have hlk : arr[i.toNat]? = some (arr.getD i.toNat 0) := by
    rw [List.getElem?_eq_getElem (by omega)]
    simp [List.getD, List.getElem?_eq_getElem (show i.toNat < arr.length by omega)]
  icases array_acc _ i (DFrac.own 1) n ⟨arr⟩ (arr.getD i.toNat 0) hi.1 hlk $$ Ha with ⟨Hv, Ha⟩
  wp_apply IntoValTyped.wp_store (t := go.byte) _ _ _ $$ Hv as Hv
  iapply HΦ
  iapply Ha $$ Hv

/-- A load of the `i`-th entry of a byte array. -/
theorem regexp.wp_load_arrW8 (l : Loc) (n : Int) (a : GoArray w8 n) (i : Int)
    (hi : 0 ≤ i ∧ i < n) :
    {{ (l ↦ a : IProp GF) }}
      (App (Val (GoInstruction (GoLoad go.byte))) (Val #(arrayIndexRef w8 i l)))
    {{ (v : w8), RET #v; l ↦ a }} := by
  iintro %Φ Ha HΦ
  obtain ⟨arr⟩ := a
  icases array_len _ _ _ _ $$ Ha with %Hlen
  have hlk : arr[i.toNat]? = some (arr.getD i.toNat 0) := by
    rw [List.getElem?_eq_getElem (by omega)]
    simp [List.getD, List.getElem?_eq_getElem (show i.toNat < arr.length by omega)]
  icases array_acc _ i (DFrac.own 1) n ⟨arr⟩ (arr.getD i.toNat 0) hi.1 hlk $$ Ha with ⟨Hv, Ha⟩
  wp_apply IntoValTyped.wp_load (t := go.byte) _ _ _ $$ Hv as Hv
  iapply HΦ
  have hs : arr.set i.toNat (arr.getD i.toNat 0) = arr := by
    simp [List.getD, List.getElem?_eq_getElem (show i.toNat < arr.length by omega)]
  ihave Ha := Ha $$ Hv
  rw [hs]
  iexact Ha

/-- `init.«0»` (`regexp.go`): with `specialBytes` owned, it returns with the array owned. -/
theorem regexp.wp_init_specialBytes (a : GoArray w8 16) :
    {{ (globalAddr _root_.Perennial.regexp.specialBytes ↦ a : IProp GF) }}
      (App (Val (@! _root_.Perennial.regexp.init.«0»)) (Val #()))
    {{ RET #(); (∃ b : GoArray w8 16, globalAddr _root_.Perennial.regexp.specialBytes ↦ b : IProp GF) }} := by
  wp_start as Ht
  wp_apply wp_string_to_bytes as %sl ⟨Hsl, -⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  ihave HI : (∃ (k : Nat) (bv : w8) (arr : GoArray w8 16) (xs : List w8), "i" ∷ i_ptr ↦ W64 (k : Int) ∗
      "b" ∷ b_ptr ↦ bv ∗ "Ht" ∷ globalAddr _root_.Perennial.regexp.specialBytes ↦ arr ∗
      "Hsl" ∷ sl ↦* xs ∗ "%Hxs" ∷ ⌜xs.length = sint.nat sl.len⌝ ∗ "%Hk" ∷ ⌜k ≤ sint.nat sl.len⌝ : IProp GF)
      $$ [i b Ht Hsl]
  · iexists 0, _, a, _; iframe; ipureintro; exact ⟨Hlen.1, Nat.zero_le _⟩
  have h14 : sint.nat sl.len = 14 := by rw [← Hlen.1]; rfl
  have hZ : sint.Z sl.len = 14 := by
    have h2 := Hlen.2; have h3 : (sint.Z sl.len).toNat = 14 := h14; omega
  wp_for HI
  by_cases hj : k < 14
  · have hc : sint.Z (W64 (k : Int)) < sint.Z sl.len := by rw [hZ]; word
    rw [decide_eq_true hc]
    simp only [↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    have hsj : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨x, hx⟩ : ∃ x, xs[k]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    simp only [h0, hc, and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index (t := go.byte) sl (sint.Z (W64 (k : Int))) xs (DFrac.own 1) x h0) $$ [Hsl] as Hsl
    · iframe; ipureintro; rw [hsj]; exact hx
    have hb : 0 ≤ sint.Z (W64 (uint.Z (x % W8 16))) ∧ sint.Z (W64 (uint.Z (x % W8 16))) < 16 := by
      constructor <;> word
    rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
    try wp_auto
    all_goals try rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
    try wp_auto
    wp_apply (regexp.wp_load_arrW8 _ 16 _ _ hb) $$ Ht as %v Ht
    try wp_auto
    wp_apply (regexp.wp_store_arrW8 _ 16 _ _ _ hb) $$ Ht as Ht
    try wp_auto
    wp_for_post
    iframe
    iexists (k + 1), _, _, xs
    rw [show W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) by word]
    iframe
    ipureintro; omega
  · have hk14 : k = 14 := by rw [h14] at Hk; omega
    have hc : ¬ sint.Z (W64 (k : Int)) < sint.Z sl.len := by rw [hZ, hk14]; word
    rw [decide_eq_false hc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    iexists arr; iexact Ht

end proof

end EtcdGrove
end Perennial

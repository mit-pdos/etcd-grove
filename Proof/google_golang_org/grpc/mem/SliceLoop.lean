/-
grpc's `mem` (grpc-mem stage 2, 2026-12-03): a range loop over a slice the loop only reads, for
`BufferSlice`'s methods (a copy of `AntHarness.wp_slice_range_ro`,
`Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/RangeRo.lean`, itself a public copy of
`Proof/go_etcd_io/raft/v3/DescribeConfChange.lean`'s private `wp_slice_for_range_ro`: neither module is
importable here).
-/
module

public import Proof.google_golang_org.grpc.mem.BufDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-! ## `BufferSlice.CopyTo`'s loop: `dst`'s contents after the bytes `F` -/

/-- `dst`'s contents after the bytes `F`. -/
abbrev grpc.mem.copyToAfter {α : Type} (F ds : List α) : List α :=
  F.take ds.length ++ ds.drop F.length

theorem grpc.mem.copyToAfter_length {α : Type} (F ds : List α) :
    (grpc.mem.copyToAfter F ds).length = ds.length := by
  simp only [grpc.mem.copyToAfter, List.length_append, List.length_take, List.length_drop]
  omega

theorem grpc.mem.copyToAfter_take {α : Type} (F ds : List α) :
    (grpc.mem.copyToAfter F ds).take (min F.length ds.length) = F.take ds.length := by
  rcases Nat.le_total F.length ds.length with h | h
  · rw [Nat.min_eq_left h]
    simp [grpc.mem.copyToAfter, List.take_of_length_le h]
  · rw [Nat.min_eq_right h]
    simp [grpc.mem.copyToAfter, List.drop_of_length_le h, List.take_take]

theorem grpc.mem.copyToAfter_drop {α : Type} (F ds : List α) :
    (grpc.mem.copyToAfter F ds).drop (min F.length ds.length) = ds.drop F.length := by
  rcases Nat.le_total F.length ds.length with h | h
  · rw [Nat.min_eq_left h]
    simp [grpc.mem.copyToAfter, List.take_of_length_le h]
  · rw [Nat.min_eq_right h]
    simp [grpc.mem.copyToAfter, List.drop_of_length_le h]

/-- One buffer's `copy` into the rest of `dst`. -/
theorem grpc.mem.copyToAfter_step {α : Type} (F c ds : List α) :
    F.take ds.length ++ (c.take (ds.drop F.length).length ++ (ds.drop F.length).drop c.length) =
      grpc.mem.copyToAfter (F ++ c) ds := by
  simp only [grpc.mem.copyToAfter, List.length_append, List.drop_drop, List.take_append,
    List.length_drop, List.append_assoc]

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

attribute [-instance] pure_wp_slice_for_range

/-- **A range loop over a slice the loop only reads** (`for i, x := range s { body }`): `P i` holds
before the `i`-th iteration, and the body ends normally. -/
theorem grpc.mem.wp_slice_range_ro {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    (t : go.GoType) [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (dq : DFrac)
    (body : GoFunc) (P : Nat → IProp GF) (Φ : val → IProp GF) :
    sl ↦*{dq} vs -∗ P 0 -∗
    □ (∀ (i : Nat) (x : V), ⌜vs[i]? = some x⌝ -∗ P i -∗ sl ↦*{dq} vs -∗
        WP (App (App (Val #body) (Val #(W64 i))) (Val #x))
          {{ bv, ⌜bv = executeVal⌝ ∗ P (i + 1) ∗ sl ↦*{dq} vs }}) -∗
    (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) -∗
    WP (App (App (Val (slice.forRange t)) (Val #sl)) (Val #body)) {{ Φ }} := by
  iintro Hs HP #Hiter HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  wp_auto
  ihave Hinv : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 j ∗ "HP" ∷ P j ∗ "Hs" ∷ sl ↦*{dq} vs ∗
      "HΦ" ∷ (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) ∗ "%Hj" ∷ ⌜j ≤ vs.length⌝ :
      IProp GF) $$ [i HP Hs HΦ]
  · iexists 0
    iframe
    ipureintro; omega
  wp_for Hinv
  by_cases hj : j < vs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := t) sl (sint.Z (W64 (j : Int))) vs dq x h0) $$ [Hs] as Hs
    · iframe; ipureintro; rw [hsj]; exact hx
    iapply wp_wand $$ (Hiter $$ %j %x %hx HP Hs)
    iintro %bv ⟨%hbv, HP, Hs⟩
    subst hbv
    iapply wp_for_post_do
    wp_auto
    iframe
    iexists (j + 1)
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    rw [hw]
    have hj1 : j + 1 ≤ vs.length := hj
    iframe
    ipureintro; exact hj1
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hjl : j = vs.length := by omega
    subst hjl
    iapply HΦ $$ HP Hs

/-! ## A loop's invariant over a list's elements: `Ψ` before index `i`, `Φ` from it on -/

theorem grpc.mem.bigSepL_ite_zero {A : Type} (l : List A) (Φ Ψ : Nat → A → IProp GF) :
    ([∗list] j ↦ y ∈ l, Φ j y) ⊢ [∗list] j ↦ y ∈ l, if j < 0 then Ψ j y else Φ j y :=
  BigSepL.bigSepL_mono fun {j _} _ => by rw [if_neg (Nat.not_lt_zero j)]

theorem grpc.mem.bigSepL_ite_len {A : Type} (l : List A) (Φ Ψ : Nat → A → IProp GF) (n : Nat)
    (hn : l.length ≤ n) :
    ([∗list] j ↦ y ∈ l, if j < n then Ψ j y else Φ j y) ⊢ [∗list] j ↦ y ∈ l, Ψ j y :=
  BigSepL.bigSepL_mono fun {j _} hj => by
    have : j < l.length := (List.getElem?_eq_some_iff.1 hj).1
    rw [if_pos (by omega)]

/-- The `i`-th step: `Φ i x` out, `Ψ i x` in. -/
theorem grpc.mem.bigSepL_ite_step {A : Type} (l : List A) (Φ Ψ : Nat → A → IProp GF) (i : Nat) (x : A)
    (h : l[i]? = some x) :
    ([∗list] j ↦ y ∈ l, if j < i then Ψ j y else Φ j y) ⊢
      Φ i x ∗ (Ψ i x -∗ [∗list] j ↦ y ∈ l, if j < i + 1 then Ψ j y else Φ j y) := by
  refine (BigSepL.bigSepL_lookup_acc_impl h).trans ?_
  rw [if_neg (Nat.lt_irrefl i)]
  iintro ⟨Hi, Hk⟩
  iframe Hi
  iintro Hpsi
  iapply Hk
  · imodintro
    iintro %j %y %hj %hji H
    by_cases hj' : j < i
    · rw [if_pos hj', if_pos (by omega : j < i + 1)]; iexact H
    · rw [if_neg hj', if_neg (by omega : ¬ j < i + 1)]; iexact H
  · rw [if_pos (Nat.lt_succ_self i)]; iexact Hpsi

/-- The element at index `i` of `bufs.map GoInterface.ok`. -/
theorem grpc.mem.getElem?_map_ok (bufs : List GoInterfaceOk) (i : Nat) (x : GoInterface)
    (hx : (bufs.map GoInterface.ok)[i]? = some x) :
    ∃ b, bufs[i]? = some b ∧ x = GoInterface.ok b := by
  rw [List.getElem?_map] at hx
  cases h : bufs[i]? with
  | none => rw [h] at hx; cases hx
  | some b => rw [h] at hx; exact ⟨b, rfl, (Option.some.inj hx).symm⟩

end proof

end EtcdGrove
end Perennial

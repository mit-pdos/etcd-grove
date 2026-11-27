/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/wait/deadlineHeap__pop.lean` (etcd-io/etcd#22495). Lean-first
(no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.wait.deadlineHeap__pop
public import Perennial.Std.List

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- `pop`'s first steps keep the contents: the last element moved to the front, the slice cut
before the last, is a permutation of the tail. -/
theorem dheap_pop_perm {A : Type} (xs : List A) (x : A) (hx : xs[xs.length - 1]? = some x)
    (h : 0 < xs.length) :
    subslice 0 (xs.length - 1) (xs.set 0 x) ≡ₚ xs.tail := by
  unfold subslice
  rw [List.drop_zero]
  match xs, h with
  | x0 :: rest, _ =>
    rcases List.eq_nil_or_concat rest with rfl | ⟨L, b, rfl⟩
    · simp
    · simp only [List.concat_eq_append, List.length_cons, List.length_append, List.length_nil,
        Nat.add_sub_cancel] at hx ⊢
      have hb : x = b := by
        rw [show L.length + 1 = (x0 :: L).length from rfl] at hx
        rw [show x0 :: (L ++ [b]) = (x0 :: L) ++ [b] from rfl,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hx
        simp at hx; exact hx.symm
      subst hb
      simp only [List.set_cons_zero, List.tail_cons, List.take_succ_cons]
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact List.perm_append_comm (l₁ := [x]) (l₂ := L)

/-- `pop`'s right child index `2*i+2` does not overflow for `i < 2 ^ 62 - 1`. -/
theorem dheap_child_r (iv : w64) (h0 : 0 ≤ sint.Z iv) (h1 : sint.Z iv < 2 ^ 62 - 1) :
    sint.Z (W64 2 * iv + W64 1 + W64 1) = 2 * sint.Z iv + 2 := by
  have hl : sint.Z (W64 2 * iv + W64 1) = 2 * sint.Z iv + 1 := by word
  have h1' : sint.Z (W64 1) = 1 := by word
  have hb : -(2 ^ 64 : Int) ≤ 2 * ((2 * sint.Z iv + 1) + 1) ∧
      2 * ((2 * sint.Z iv + 1) + 1) < 2 ^ 64 := by
    constructor <;> word
  exact (Perennial.word.toInt_add_eq (W64 2 * iv + W64 1) (W64 1) hl h1' hb).trans (by word)

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.wait.Assumptions]

theorem wait.deadlineHeap.pop.wp_proof : wait.deadlineHeap.pop.spec (GF := GF) (hG := hG) := by
  intro hp sl xs Hne Hlt
  wp_start as ⟨Hh, Hho⟩
  iunfold dheapOwn at Hho
  icases Hho with ⟨Hsl, Hcap⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hsl
  have hsl : sint.Z sl.len = (xs.length : Int) := by rw [Hlen.1]; have := Hlen.2; word
  obtain ⟨x0, hx0⟩ : ∃ v, xs[(sint.Z (W64 0)).toNat]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by simp; omega)⟩
  have hn0 : 0 ≤ sint.Z (sl.len - W64 1) ∧ sint.Z (sl.len - W64 1) < sint.Z sl.len ∧
      sint.Z (sl.len - W64 1) = (xs.length : Int) - 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> word
  obtain ⟨xl, hxl⟩ : ∃ v, xs[(sint.Z (sl.len - W64 1)).toNat]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  wp_auto
  rw [if_pos (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len by
    constructor <;> word)]
  wp_apply wp_load_slice_index sl (sint.Z (W64 0)) xs (DFrac.own 1) x0 (by word) $$ [Hsl] as Hsl
  · iframe; ipureintro; exact hx0
  try wp_auto
  rw [if_pos (show 0 ≤ sint.Z (sl.len - W64 1) ∧ sint.Z (sl.len - W64 1) < sint.Z sl.len from
    ⟨hn0.1, hn0.2.1⟩)]
  wp_apply wp_load_slice_index sl (sint.Z (sl.len - W64 1)) xs (DFrac.own 1) xl hn0.1 $$ [Hsl]
    as Hsl
  · iframe; ipureintro; exact hxl
  try wp_auto
  rw [if_pos (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len by
    constructor <;> word)]
  wp_apply wp_store_slice_index sl (sint.Z (W64 0)) xs xl $$ [Hsl] as Hsl
  · iframe; ipureintro; constructor <;> word
  try wp_auto
  rw [if_pos (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (sl.len - W64 1) ∧
      sint.Z (sl.len - W64 1) ≤ sint.Z sl.cap by refine ⟨?_, ?_, ?_⟩ <;> word)]
  icases ownSlice_slice_with_cap (V := w64) (W64 0) (sl.len - W64 1) sl _
      ⟨by word, by word, by word⟩ $$ [Hsl Hcap] with ⟨-, Hsl, Hcap⟩
  · iframe
  generalize hs2 : slice.slice sl w64 (W64 0) (sl.len - W64 1) = s2 at *
  have hs2len : sint.Z s2.len = (xs.length : Int) - 1 := by
    rw [← hs2]; simp only [slice.slice]; word
  have hz0 : subslice (sint.nat (W64 0)) (sint.nat (sl.len - W64 1))
      (xs.set 0 xl) ≡ₚ xs.tail := by
    have h1 : sint.nat (W64 0) = 0 := by word
    have h2 : sint.nat (sl.len - W64 1) = xs.length - 1 := by word
    have h4 : (sint.Z (sl.len - W64 1)).toNat = xs.length - 1 := by word
    rw [h1, h2]
    rw [h4] at hxl
    exact dheap_pop_perm xs xl hxl Hne
  have Hfin : ∀ zs : List w64, zs ≡ₚ xs.tail → xs.head? = some x0 ∧ xs ≡ₚ x0 :: zs := by
    intro zs hz
    have h0 : (sint.Z (W64 0)).toNat = 0 := by word
    rw [h0] at hx0
    match xs, Hne, hx0 with
    | a :: t, _, hx0 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx0
      subst hx0
      exact ⟨rfl, List.Perm.cons _ hz.symm⟩
  wp_auto
  ihave HI : (∃ (iv : w64) (zs : List w64),
      "i" ∷ i_ptr ↦ iv ∗ "Hsl" ∷ s2 ↦* zs ∗
      "%Hi" ∷ ⌜zs.Perm xs.tail ∧ 0 ≤ sint.Z iv ∧ sint.Z iv < 2 ^ 62 - 1⌝ : IProp GF) $$ [i Hsl]
  · iexists _, _; iframe; ipureintro
    refine ⟨hz0, ?_, ?_⟩ <;> word
  wp_for HI
  have Hzl : (zs.length : Int) = xs.length - 1 := by
    rw [Hi.1.length_eq, List.length_tail]; omega
  have hl : sint.Z (W64 2 * iv + W64 1) = 2 * sint.Z iv + 1 := by word
  have hr := dheap_child_r iv Hi.2.1 Hi.2.2
  wp_if_destruct
  · wp_for_post
    iapply HΦ
    iexists s2, zs
    iframe Hh
    iunfold dheapOwn
    iframe
    ipureintro; exact Hfin zs Hi.1
  -- `l < n`: `c := l`; `if r := l + 1; r < n && s[r] < s[l] { c = r }`
  wp_join iprop(∃ cv : w64, "c" ∷ c_ptr ↦ cv ∗ "Hsl" ∷ s2 ↦* zs ∗ "s" ∷ s_ptr ↦ s2 ∗
      "n" ∷ n_ptr ↦ (sl.len - W64 1) ∗
      "%Hc" ∷ ⌜sint.Z iv < sint.Z cv ∧ sint.Z cv < sint.Z (sl.len - W64 1)⌝) with [c Hsl s r l n]
    as ⟨%cv, c, Hsl, s, n, %Hc⟩
  · obtain ⟨zr, hzr⟩ : ∃ v, zs[(sint.Z (W64 2 * iv + W64 1 + W64 1)).toNat]? = some v :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨zl, hzl⟩ : ∃ v, zs[(sint.Z (W64 2 * iv + W64 1)).toNat]? = some v :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    try wp_auto
    rw [if_pos (show 0 ≤ sint.Z (W64 2 * iv + W64 1 + W64 1) ∧
      sint.Z (W64 2 * iv + W64 1 + W64 1) < sint.Z s2.len by constructor <;> omega)]
    wp_apply wp_load_slice_index s2 _ zs (DFrac.own 1) zr (by omega) $$ [Hsl] as Hsl
    · iframe; ipureintro; exact hzr
    try wp_auto
    rw [if_pos (show 0 ≤ sint.Z (W64 2 * iv + W64 1) ∧
      sint.Z (W64 2 * iv + W64 1) < sint.Z s2.len by constructor <;> omega)]
    wp_apply wp_load_slice_index s2 _ zs (DFrac.own 1) zl (by omega) $$ [Hsl] as Hsl
    · iframe; ipureintro; exact hzl
    try wp_auto
    wp_if_destruct
    · isplitl []
      · ipureintro; trivial
      iexists _
      iframe
      ipureintro; constructor <;> omega
    · isplitl []
      · ipureintro; trivial
      iexists _
      iframe
      ipureintro; constructor <;> omega
  · iexists _
    iframe
    ipureintro; constructor <;> omega
  -- `if s[i] <= s[c] { break }`, else swap them and go on at `c`
  obtain ⟨zi, hzi⟩ : ∃ v, zs[(sint.Z iv).toNat]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨zc, hzc⟩ : ∃ v, zs[(sint.Z cv).toNat]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [if_pos (show 0 ≤ sint.Z iv ∧ sint.Z iv < sint.Z s2.len by constructor <;> omega)]
  wp_apply wp_load_slice_index s2 _ zs (DFrac.own 1) zi Hi.2.1 $$ [Hsl] as Hsl
  · iframe; ipureintro; exact hzi
  try wp_auto
  rw [if_pos (show 0 ≤ sint.Z cv ∧ sint.Z cv < sint.Z s2.len by constructor <;> omega)]
  wp_apply wp_load_slice_index s2 _ zs (DFrac.own 1) zc (by omega) $$ [Hsl] as Hsl
  · iframe; ipureintro; exact hzc
  try wp_auto
  wp_if_destruct
  · wp_for_post
    iapply HΦ
    iexists s2, zs
    iframe Hh
    iunfold dheapOwn
    iframe
    ipureintro; exact Hfin zs Hi.1
  rw [if_pos (show 0 ≤ sint.Z iv ∧ sint.Z iv < sint.Z s2.len by constructor <;> omega)]
  try wp_auto
  rw [if_pos (show 0 ≤ sint.Z cv ∧ sint.Z cv < sint.Z s2.len by constructor <;> omega)]
  try wp_auto
  rw [if_pos (show 0 ≤ sint.Z cv ∧ sint.Z cv < sint.Z s2.len by constructor <;> omega)]
  wp_apply wp_load_slice_index s2 _ zs (DFrac.own 1) zc (by omega) $$ [Hsl] as Hsl
  · iframe; ipureintro; exact hzc
  try wp_auto
  rw [if_pos (show 0 ≤ sint.Z iv ∧ sint.Z iv < sint.Z s2.len by constructor <;> omega)]
  wp_apply wp_load_slice_index s2 _ zs (DFrac.own 1) zi Hi.2.1 $$ [Hsl] as Hsl
  · iframe; ipureintro; exact hzi
  try wp_auto
  wp_apply wp_store_slice_index s2 (sint.Z iv) zs zc $$ [Hsl] as Hsl
  · iframe; ipureintro; constructor <;> omega
  try wp_auto
  wp_apply wp_store_slice_index s2 (sint.Z cv) (zs.set (sint.Z iv).toNat zc) zi $$ [Hsl] as Hsl
  · iframe; ipureintro; simp only [List.length_set]; constructor <;> omega
  try wp_auto
  wp_for_post
  iframe
  iexists cv, _
  iframe
  ipureintro
  refine ⟨(Permutation_insert_swap zs _ _ zi zc hzi hzc).trans Hi.1, by omega, by omega⟩

end proof

end EtcdGrove
end Perennial

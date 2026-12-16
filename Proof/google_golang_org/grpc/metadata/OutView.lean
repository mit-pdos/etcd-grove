/-
**The map `metadata.FromOutgoingContext` builds, as a view** (pinEb, 2026-12-16): `outView m g`, the map
`m`'s keys are `g`'s and each value a fresh, fully owned slice holding `g`'s values at its key; the laws
of its two loops (`outView_insert`: `out[k] = copyOf(v)` for a key not yet present; `outView_add`:
`out[k] = append(out[k], v)`) and of the views (`rawView_nil`, `rawView_snoc_nil`, `rawView_snoc_pair`:
what the rows add, pair by pair), and the facts `withVersion`/`WithRequireLeader` use of a `rawMD` view.
Lean-first.
-/
module

public import Proof.context.LibKeys
public import Proof.strings.Lower
public import Perennial.Spec.context.WithValue

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

namespace metadata

/-- Every ASCII word with no upper-case letter lowers to itself. -/
theorem lowersTo_self : ∀ w : GoString, strings.lowersTo w w = true
  | [] => rfl
  | b :: w => by
    simp only [strings.lowersTo, strings.lowerAlts, List.any_cons, List.isPrefixOf,
      beq_self_eq_true, Bool.true_and, List.length_singleton, List.drop_succ_cons, List.drop_zero,
      lowersTo_self w, Bool.true_or]

theorem rowPairs_append_pair : ∀ (r : List GoString) (x y : GoString), r.length % 2 = 0 →
    rowPairs (r ++ [x, y]) = rowPairs r ++ [(x, y)]
  | [], _, _, _ => rfl
  | [_], _, _, h => by simp at h
  | a :: b :: rest, x, y, h => by
    simp only [List.cons_append, rowPairs]
    rw [rowPairs_append_pair rest x y (by simp at h; omega)]

/-- A key of a row's pairs is at an even index of the row. -/
theorem rowPairs_fst : ∀ (r : List GoString) (k v : GoString), (k, v) ∈ rowPairs r →
    ∃ (i : Nat) (h : i < r.length), i % 2 = 0 ∧ r[i] = k
  | [], _, _, h => by simp [rowPairs] at h
  | [_], _, _, h => by simp [rowPairs] at h
  | a :: b :: rest, k, v, h => by
    simp only [rowPairs, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, -⟩ | h
    · exact ⟨0, by simp, rfl, rfl⟩
    · obtain ⟨i, hi, h2, hk⟩ := rowPairs_fst rest k v h
      exact ⟨i + 2, by simp; omega, by omega, by simpa using hk⟩

/-- `g` with `y` appended to the values of `x`. -/
def viewAdd (g : GoString → Option (List GoString)) (x y : GoString) :
    GoString → Option (List GoString) :=
  fun k => if k = x then some ((g x).getD [] ++ [y]) else g k

theorem rawView_nil (M : GMap GoString (List GoString)) : rawView M [] = fun k => M !! k := by
  funext k
  unfold rawView rowsVals
  cases h : M !! k <;> simp

theorem rawView_snoc_nil (M : GMap GoString (List GoString)) (R : List (List GoString)) :
    rawView M (R ++ [[]]) = rawView M R := by
  funext k
  have : (R ++ [[]]).flatMap rowPairs = R.flatMap rowPairs := by simp [rowPairs]
  simp only [rawView, rowsVals, this]

theorem rowsVals_nil_of' (L : List (GoString × GoString)) (k : GoString)
    (h : k ∉ L.map Prod.fst) : L.filterMap (fun p => if p.1 = k then some p.2 else none) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro p hp
  by_cases hpk : p.1 = k
  · exact absurd (List.mem_map.2 ⟨p, hp, hpk⟩) h
  · simp [hpk]

theorem rawView_snoc_pair (M : GMap GoString (List GoString)) (R : List (List GoString))
    (r : List GoString) (x y : GoString) (h : r.length % 2 = 0) :
    rawView M (R ++ [r ++ [x, y]]) = viewAdd (rawView M (R ++ [r])) x y := by
  funext k
  have hp : (R ++ [r ++ [x, y]]).flatMap rowPairs = (R ++ [r]).flatMap rowPairs ++ [(x, y)] := by
    simp [List.flatMap_append, rowPairs_append_pair r x y h]
  unfold rawView viewAdd rowsVals
  rw [hp]
  generalize (R ++ [r]).flatMap rowPairs = L
  by_cases hk : k = x
  · subst hk
    by_cases c : (M !! k).isSome = true ∨ k ∈ L.map Prod.fst
    · simp only []
      split
      · simp
      · rename_i hn
        exact absurd (Or.inr (by simp)) hn
    · have hn : M !! k = none := by
        cases hm : M !! k with
        | none => rfl
        | some _ => exact absurd (Or.inl (by simp [hm])) c
      have hl : k ∉ L.map Prod.fst := fun hh => c (Or.inr hh)
      have h1 : k ∈ List.map Prod.fst (L ++ [(k, y)]) := by simp
      simp [hn, hl, rowsVals_nil_of' L k hl]
  · have hm : (k ∈ List.map Prod.fst (L ++ [(x, y)])) ↔ k ∈ List.map Prod.fst L := by simp [hk]
    simp [hk, Ne.symm hk]
    simp only [hm]

/-- A key of a `rawMD`'s view is lower case. -/
theorem rawView_lower (M : GMap GoString (List GoString)) (rows : List (List GoString))
    (hok : rawOk M rows) (k : GoString) (h : (rawView M rows k).isSome) : rawKeyLower k := by
  unfold rawView at h
  split at h
  · rename_i c
    rcases c with c | c
    · exact hok.1 k c
    · obtain ⟨⟨k', v⟩, hp, rfl⟩ := List.mem_map.1 c
      obtain ⟨row, hrow, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨i, hi, hi2, hk⟩ := rowPairs_fst row k' v hp
      rw [← hk]
      exact (hok.2 row hrow).2 i hi hi2
  · simp at h

end metadata

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The map `m` holds the view `g`**: the same keys, and at each a fresh slice (with its capacity)
holding `g`'s values. -/
def metadata.outView (m : GMap GoString GoSlice) (g : GoString → Option (List GoString)) : IProp GF :=
  iprop(⌜∀ k, (m !! k).isSome = (g k).isSome⌝ ∗
    [∗map] k ↦ sl ∈ m, ∃ vs : List GoString,
      sl ↦* vs ∗ ownSliceCap GoString sl (DFrac.own 1) ∗ ⌜g k = some vs⌝)

theorem metadata.outView_empty : ⊢ metadata.outView (GF := GF) ∅ (fun _ => none) := by
  unfold metadata.outView
  isplitl []
  · ipureintro; intro k; rfl
  · iapply BigSepM.bigSepM_empty.2; iempintro

/-- Moving entries whose view did not change. -/
theorem metadata.outView_mono_ne (m : GMap GoString GoSlice) (g g' : GoString → Option (List GoString))
    (x : GoString) (hm : m !! x = none) (h : ∀ k, k ≠ x → g' k = g k) :
    ([∗map] k ↦ sl ∈ m, ∃ vs : List GoString,
      sl ↦* vs ∗ ownSliceCap GoString sl (DFrac.own 1) ∗ ⌜g k = some vs⌝ : IProp GF) ⊢
    [∗map] k ↦ sl ∈ m, ∃ vs : List GoString,
      sl ↦* vs ∗ ownSliceCap GoString sl (DFrac.own 1) ∗ ⌜g' k = some vs⌝ := by
  apply BigSepM.bigSepM_mono
  intro k sl hk
  have hne : k ≠ x := by
    rintro rfl
    have : m !! k = some sl := hk
    rw [hm] at this; cases this
  iintro ⟨%vs, Hs, Hc, %Hg⟩
  iexists vs
  iframe
  ipureintro
  rw [h k hne]; exact Hg

/-- **`out[x] = s`** for a key `x` not in the view, `s` a fresh slice holding `vs`. -/
theorem metadata.outView_insert (m : GMap GoString GoSlice) (g : GoString → Option (List GoString))
    (x : GoString) (s : GoSlice) (vs : List GoString) (hx : g x = none) :
    metadata.outView (GF := GF) m g ∗ s ↦* vs ∗ ownSliceCap GoString s (DFrac.own 1) ⊢
      metadata.outView (<[x := s]> m) (fun k => if k = x then some vs else g k) := by
  unfold metadata.outView
  iintro ⟨⟨%Hd, Hm⟩, Hs, Hc⟩
  have hmx : m !! x = none := by
    have := Hd x; rw [hx] at this; cases h : m !! x <;> simp_all
  isplitl []
  · ipureintro; intro k
    by_cases hk : k = x
    · subst hk; simp
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm hk)]; simp [hk, Hd k]
  iapply (BigSepM.bigSepM_insert hmx).2
  isplitl [Hs Hc]
  · iexists vs; iframe; ipureintro; simp
  iapply metadata.outView_mono_ne m g _ x hmx (fun k hk => by simp [hk]) $$ Hm

/-- **`out[x] = append(out[x], y)`**: the slice at `x` (`nil` when there is none) holds `x`'s view; the
appended slice in its place gives the view `viewAdd g x y`. -/
theorem metadata.outView_add (m : GMap GoString GoSlice) (g : GoString → Option (List GoString))
    (x y : GoString) :
    metadata.outView (GF := GF) m g ⊢ ∃ vs0 : List GoString,
      ((m !! x).getD (zero_val GoSlice)) ↦* vs0 ∗
      ownSliceCap GoString ((m !! x).getD (zero_val GoSlice)) (DFrac.own 1) ∗
      ⌜vs0 = (g x).getD []⌝ ∗
      (∀ s' : GoSlice, s' ↦* (vs0 ++ [y]) -∗ ownSliceCap GoString s' (DFrac.own 1) -∗
        metadata.outView (<[x := s']> m) (metadata.viewAdd g x y)) := by
  unfold metadata.outView
  iintro ⟨%Hd, Hm⟩
  cases hx : m !! x with
  | none =>
    have hg : g x = none := by
      have := Hd x; rw [hx] at this; cases h : g x <;> simp_all
    simp only [Option.getD_none, hg]
    rw [show zero_val GoSlice = slice.nil from rfl]
    iexists []
    isplitl []; · iapply ownSlice_nil
    isplitl []; · iapply ownSliceCap_nil
    isplitl []; · ipureintro; rfl
    iintro %s' Hs Hc
    isplitl []
    · ipureintro; intro k
      by_cases hk : k = x
      · subst hk; simp [metadata.viewAdd]
      · rw [GMap.lookup_insert_ne _ _ (Ne.symm hk)]; simp [metadata.viewAdd, hk, Hd k]
    iapply (BigSepM.bigSepM_insert hx).2
    isplitl [Hs Hc]
    · iexists _; iframe; ipureintro; simp [metadata.viewAdd, hg]
    iapply metadata.outView_mono_ne m g _ x hx (fun k hk => by simp [metadata.viewAdd, hk]) $$ Hm
  | some sl0 =>
    simp only [Option.getD_some]
    icases (BigSepM.bigSepM_delete hx).1 $$ Hm with ⟨⟨%vs0, Hs0, Hc0, %Hg0⟩, Hrest⟩
    iexists vs0
    iframe Hs0 Hc0
    isplitl []; · ipureintro; simp [Hg0]
    iintro %s' Hs Hc
    isplitl []
    · ipureintro; intro k
      by_cases hk : k = x
      · subst hk; simp [metadata.viewAdd]
      · rw [GMap.lookup_insert_ne _ _ (Ne.symm hk)]; simp [metadata.viewAdd, hk, Hd k]
    iapply BigSepM.bigSepM_insert_delete.2
    isplitl [Hs Hc]
    · iexists _; iframe; ipureintro; simp [metadata.viewAdd, Hg0]
    iapply metadata.outView_mono_ne (GMap.delete x m) g _ x (GMap.lookup_delete m x)
      (fun k hk => by simp [metadata.viewAdd, hk]) $$ Hrest

/-- (moved from `AppendToOutgoingContext.lean`, pinEb) grpc's key `mdOutgoingKey{}` (an empty struct) is comparable. -/
theorem metadata.mdOutgoingKey_comparableN [google_golang_org.grpc.metadata.Assumptions] :
    reflect.comparableN 2 google_golang_org.grpc.metadata.mdOutgoingKey.ty = some true := by
  have hu : underlying google_golang_org.grpc.metadata.mdOutgoingKey.ty =
      go.GoType.StructType google_golang_org.grpc.metadata.mdOutgoingKey.fields := go.is_underlying
  have hf : google_golang_org.grpc.metadata.mdOutgoingKey.fields = [] := by
    unfold google_golang_org.grpc.metadata.mdOutgoingKey.fields; rfl
  have hm : go.layoutModelled google_golang_org.grpc.metadata.mdOutgoingKey.ty = false := by
    unfold google_golang_org.grpc.metadata.mdOutgoingKey.ty
    simp [go.layoutModelled, go.layoutModelledNames]
  simp [reflect.comparableN, hu, hf, hm, reflect.allTrue]

end iris

end EtcdGrove
end Perennial

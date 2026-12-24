/-
The loop lemmas of the sort over a comparison function that is right only on the elements that satisfy `P`
(`SortOnDefs.lean`): Perennial's (`InsertionSortBasics.lean`, `PartitionBasics.lean`), with the elements
compared shown to satisfy it.
-/
module

public import Perennial.Proof.slices.InsertionSortBasics
public import Perennial.Proof.slices.PartitionBasics
public import Proof.slices.SortOnDefs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial

open Iris Iris.ProgramLogic Iris.Std
open Iris.BI hiding decide_true

namespace slices

set_option hygiene false in
/-- Proof script shared by the two copies in `partitionCmpFunc`. -/
macro "part_loop1_on" : tactic => `(tactic| (
  wp_bind (App (App (App (Val doFor) _) _) _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
    partInv R data a b xp xs i_ptr j_ptr true false))) $$ [HI]
  · iapply (wp_part_loop1On (Et := Et) P R data a b xp xs i_ptr j_ptr data_ptr a_ptr cmp_ptr
      cmp_code Hab_bound Hlen HP) $$ Hpkg Hcmp a data cmp HI
  iintro %v ⟨%Hv, HI⟩
  subst Hv
  wp_auto))

set_option hygiene false in
/-- Proof script shared by the two copies in `partitionCmpFunc`. -/
macro "part_loop2_on" : tactic => `(tactic| (
  wp_bind (App (App (App (Val doFor) _) _) _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
    partInv R data a b xp xs i_ptr j_ptr true true))) $$ [HI]
  · iapply (wp_part_loop2On (Et := Et) P R data a b xp xs i_ptr j_ptr data_ptr a_ptr cmp_ptr
      cmp_code Hab_bound Hlen HP) $$ Hpkg Hcmp a data cmp HI
  iintro %v ⟨%Hv, HI⟩
  subst Hv
  wp_auto))

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : slices.Assumptions]
variable {E : Type} [ZeroVal E] [TypedPointsto (GF := GF) E] {Et : go.GoType}
  [IntoValTyped (GF := GF) E Et]
variable (P : E → Prop) (R : E → E → Prop) [StrictWeakOrder R]

omit [ZeroVal E] [TypedPointsto (GF := GF) E] [IntoValTyped (GF := GF) E Et] [StrictWeakOrder R]
  package_sem sem in
/-- A call of the comparison function, with `cmpImplements` kept folded in the
caller's context: unfolded, its `▷` makes every symbolic execution step search
for laters to strip in all hypotheses. -/
theorem ins_wp_cmpOn (cmp_code : GoFunc) (x y : E) :
    {{ cmpImplementsOn (GF := GF) P R cmp_code ∗ ⌜P x ∧ P y⌝ }}
      (App (App (Val #cmp_code) (Val #x)) (Val #y))
    {{ (r : w64), RET #r; ⌜sint.Z r < 0 ↔ R x y⌝ }} := by
  iintro %Φ ⟨#Hc, %hxy⟩ HΦ
  unfold cmpImplementsOn
  iapply Hc $$ [] HΦ
  ipureintro; exact hxy

omit package_sem in
/-- The inner loop of `insertionSortCmpFunc` (a separate theorem, so that it
elaborates in parallel). -/
theorem ins_wp_insertion_innerOn (data : GoSlice) (a b i_val : w64) (cmp : GoFunc)
    (xs : List E) (cmp_ptr a_ptr data_ptr j_ptr : Loc) (Φ : val → IProp GF)
    (Hab_bound : 0 ≤ sint.Z a ∧ sint.Z a ≤ sint.Z b ∧ sint.Z b ≤ xs.length ∧ xs.length ≤ 2 ^ 62)
    (Hlen : xs.length = sint.nat data.len ∧ 0 ≤ sint.Z data.len)
    (irange : sint.Z a + 1 ≤ sint.Z i_val ∧ sint.Z i_val ≤ max (sint.Z a + 1) (sint.Z b))
    (Hif : sint.Z i_val < sint.Z b)
    (HP : ∀ x ∈ xs, P x) :
    ⊢ cmpImplementsOn P R cmp -∗ cmp_ptr ↦ cmp -∗ a_ptr ↦ a -∗ data_ptr ↦ data -∗
      (∃ (j_val : w64) (xs'' : List E),
        "j" ∷ j_ptr ↦ j_val ∗
        "Hxs" ∷ data ↦* xs'' ∗
        "%jrange" ∷ ⌜sint.Z a ≤ sint.Z j_val ∧ sint.Z j_val ≤ sint.Z i_val⌝ ∗
        "%Hperm2" ∷ ⌜xs ≡ₚ xs''⌝ ∗
        "%HsortedBr" ∷ ⌜InsBr R xs'' (sint.nat a) (sint.nat i_val) (sint.nat j_val)⌝ ∗
        "%Houtside2" ∷ ⌜OutsideSame xs xs'' (sint.nat a) (sint.nat b)⌝ : IProp GF) -∗
      (∀ xs'' : List E, data ↦* xs'' ∗ cmp_ptr ↦ cmp ∗ a_ptr ↦ a ∗ data_ptr ↦ data ∗
        ⌜xs ≡ₚ xs'' ∧ IsSortedSeg R xs'' (sint.nat a) (sint.nat i_val + 1) ∧
          OutsideSame xs xs'' (sint.nat a) (sint.nat b)⌝ -∗ Φ executeVal) -∗
      WP (((doFor
          glv(λ: <>,
              if: ![go.int] #j_ptr >⟨go.int⟩ ![go.int] #a_ptr then
                (let: "$a0" := ![Et] ((IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #j_ptr)) in
                    let: "$a1" :=
                      ![Et]
                        ((IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #j_ptr -⟨go.int⟩ #(W64 1))) in
                      (![go.FunctionType (go.Signature [Et, Et] false [go.int])] #cmp_ptr "$a0") "$a1") <⟨go.int⟩
                  #(W64 0) else
                #false))
        glv(λ: <>,
            let: "$l0" := (IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #j_ptr) in
              let: "$l1" := (IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #j_ptr -⟨go.int⟩ #(W64 1)) in
                let: "$r0" := ![Et] ((IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #j_ptr -⟨go.int⟩ #(W64 1))) in
                  let: "$r1" := ![Et] ((IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #j_ptr)) in
                    do: "$l0" <-[Et] "$r0" ;;; do: "$l1" <-[Et] "$r1"))
      glv(λ: <>, do: #j_ptr <-[go.int] ![go.int] #j_ptr -⟨go.int⟩ #(W64 1))) {{ Φ }} := by
  iintro #Hcmp cmp a data HI2 HΦ
  wp_for HI2
  have hlen'' := Hperm2.length_eq
  wp_if_destruct
  · list_elem xs'' (sint.nat j_val) as x0
    list_elem xs'' (sint.nat (j_val - W64 1)) as x1
    slice_index_if
    wp_apply wp_load_slice_index data (sint.Z j_val) xs'' _ x0 (by omega) $$ [Hxs] with Hxs
    · iframe Hxs; ipureintro; exact Hx0_lookup
    slice_index_if
    wp_apply wp_load_slice_index data (sint.Z (j_val - W64 1)) xs'' _ x1 (by word) $$ [Hxs]
      with Hxs
    · iframe Hxs; ipureintro; exact Hx1_lookup
    wp_apply ins_wp_cmpOn P R cmp $$ [] with %r %Hr
    · isplitl []; · iexact Hcmp
      ipureintro; exact ⟨onLookup HP (by assumption) Hx0_lookup, onLookup HP (by assumption) Hx1_lookup⟩
    cleanup_bool_decide
    by_cases hc : sint.Z r < sint.Z (W64 0)
    · simp only [hc, _root_.decide_true, ↓reduceIte]
      wp_auto
      slice_index_if
      wp_auto
      slice_index_if
      wp_auto
      slice_index_if
      wp_apply wp_load_slice_index data (sint.Z (j_val - W64 1)) xs'' _ x1 (by word) $$ [Hxs]
        with Hxs
      · iframe Hxs; ipureintro; exact Hx1_lookup
      slice_index_if
      wp_apply wp_load_slice_index data (sint.Z j_val) xs'' _ x0 (by omega) $$ [Hxs] with Hxs
      · iframe Hxs; ipureintro; exact Hx0_lookup
      wp_pures
      wp_apply wp_store_slice_index data (sint.Z j_val) xs'' x1 $$ [Hxs] with Hxs
      · iframe Hxs; ipureintro; omega
      wp_pures
      wp_apply wp_store_slice_index data (sint.Z (j_val - W64 1)) _ x0 $$ [Hxs] with Hxs
      · iframe Hxs; ipureintro; simp only [List.length_set]; word
      wp_for_post
      iframe
      iexists (j_val - W64 1), _
      iframe
      ipureintro
      have hj1 : sint.nat (j_val - W64 1) = sint.nat j_val - 1 := by word
      rw [show (sint.Z (j_val - W64 1)).toNat = sint.nat j_val - 1 from hj1,
        show (sint.Z j_val).toNat = sint.nat j_val from rfl]
      rw [hj1] at Hx1_lookup ⊢
      have hR := Hr.1 (by word)
      refine ⟨⟨by word, by word⟩, ?_, ?_, ?_⟩
      · exact Hperm2.trans (swap_perm _ _ _ _ _ Hx1_lookup Hx0_lookup)
      · exact insBr_swap R _ _ _ _ _ _ HsortedBr (by word) (by word) Hx0_lookup Hx1_lookup hR
      · exact outsideSame_trans _ _ _ _ _ Houtside2
          (outsideSame_swap _ _ _ _ _ _ _ ⟨by word, by word⟩ ⟨by word, by word⟩)
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      iapply HΦ
      iframe
      ipureintro
      have hj1 : sint.nat (j_val - W64 1) = sint.nat j_val - 1 := by word
      rw [hj1] at Hx1_lookup
      have hR : ¬ R x0 x1 := fun h => hc (Hr.2 h)
      refine ⟨Hperm2, ?_, Houtside2⟩
      exact insBr_done_cmp R _ _ _ _ _ _ HsortedBr (by word) (by word) Hx0_lookup Hx1_lookup hR
  · iapply HΦ
    iframe
    ipureintro
    refine ⟨Hperm2, ?_, Houtside2⟩
    exact insBr_done_a R _ _ _ _ HsortedBr (by word)

omit package_sem in
/-- The loop of `partialInsertionSortCmpFunc` that shifts the smaller element
`data[i-1]` to the left (a separate theorem, so that it elaborates in parallel). -/
theorem ins_wp_shift_leftOn (data : GoSlice) (a b i_val : w64) (cmp_code : GoFunc)
    (xs : List E) (cmp_ptr a_ptr data_ptr i_ptr j_ptr : Loc)
    (Header : header R xs (sint.nat a) (sint.nat b))
    (Hab_bound : 0 ≤ sint.Z a ∧ sint.Z a < sint.Z b ∧ sint.Z b ≤ xs.length ∧ xs.length ≤ 2 ^ 62)
    (Hlen : xs.length = sint.nat data.len ∧ 0 ≤ sint.Z data.len)
    (irange : sint.Z a + 1 ≤ sint.Z i_val ∧ sint.Z i_val ≤ sint.Z b)
    (Hib : sint.Z i_val < sint.Z b)
    (HP : ∀ x ∈ xs, P x) :
    ⊢ cmpImplementsOn P R cmp_code -∗ cmp_ptr ↦ cmp_code -∗ a_ptr ↦ a -∗ data_ptr ↦ data -∗
      i_ptr ↦ i_val -∗
      (∃ (jl : w64) (xs3 : List E),
        "jl" ∷ j_ptr ↦ jl ∗
        "Hxs" ∷ data ↦* xs3 ∗
        "%jrange" ∷ ⌜sint.Z a ≤ sint.Z jl ∧ sint.Z jl ≤ sint.Z i_val - 1⌝ ∗
        "%Hperm3" ∷ ⌜xs ≡ₚ xs3⌝ ∗
        "%HsortedBr" ∷ ⌜InsBr R xs3 (sint.nat a) (sint.nat i_val - 1) (sint.nat jl)⌝ ∗
        "%Houtside3" ∷ ⌜OutsideSame xs xs3 (sint.nat a) (sint.nat b)⌝ : IProp GF) -∗
      WP (((doFor glv(λ: <>, ![go.int] #j_ptr ≥⟨go.int⟩ #(W64 1)))
        glv(λ: <>,
            (if:
                (Convert go.untypedBool go.bool)
                  ((GoUnOp GoNot go.bool)
                    ((let: "$a0" := ![Et] ((IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #j_ptr)) in
                        let: "$a1" :=
                          ![Et]
                            ((IndexRef Et.SliceType)
                              (![Et.SliceType] #data_ptr, ![go.int] #j_ptr -⟨go.int⟩ #(W64 1))) in
                          (![go.FunctionType (go.Signature [Et, Et] false [go.int])] #cmp_ptr "$a0") "$a1") <⟨go.int⟩
                      #(W64 0))) then
                doBreak #() else do: #()) ;;;
              let: "$l0" := (IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #j_ptr) in
                let: "$l1" := (IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #j_ptr -⟨go.int⟩ #(W64 1)) in
                  let: "$r0" := ![Et] ((IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #j_ptr -⟨go.int⟩ #(W64 1))) in
                    let: "$r1" := ![Et] ((IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #j_ptr)) in
                      do: "$l0" <-[Et] "$r0" ;;; do: "$l1" <-[Et] "$r1"))
      glv(λ: <>, do: #j_ptr <-[go.int] ![go.int] #j_ptr -⟨go.int⟩ #(W64 1)))
      {{ v, ⌜v = executeVal⌝ ∗ ∃ xs3,
        "Hxs" ∷ data ↦* xs3 ∗ "i" ∷ i_ptr ↦ i_val ∗ "a" ∷ a_ptr ↦ a ∗
        "data" ∷ data_ptr ↦ data ∗ "cmp" ∷ cmp_ptr ↦ cmp_code ∗
        "%Hperm3" ∷ ⌜xs ≡ₚ xs3⌝ ∗
        "%Hsorted3" ∷ ⌜IsSortedSeg R xs3 (sint.nat a) (sint.nat i_val)⌝ ∗
        "%Houtside3" ∷ ⌜OutsideSame xs xs3 (sint.nat a) (sint.nat b)⌝ }} := by
  iintro #Hcmp cmp a data i HL
  have hi1 : sint.nat (i_val - W64 1) = sint.nat i_val - 1 := by word
  wp_for HL
  have Header2' := header_preserve R xs xs3 _ _ Header Hperm3 Houtside3 (by word)
  have hlen3 := Hperm3.length_eq
  have hsi : sint.nat i_val - 1 + 1 = sint.nat i_val := by word
  by_cases Hjl : sint.Z (W64 1) ≤ sint.Z jl
  case neg =>
    simp only [Hjl, decide_false, Bool.false_eq_true, ↓reduceIte]
    isplitl []
    · itrivial
    iexists xs3
    iframe
    ipureintro
    refine ⟨Hperm3, ?_, Houtside3⟩
    rw [← hsi]
    exact insBr_done_a R _ _ _ _ HsortedBr (by word)
  simp only [Hjl, _root_.decide_true, ↓reduceIte]
  wp_auto
  list_elem xs3 (sint.nat jl) as y0
  list_elem xs3 (sint.nat (jl - W64 1)) as y1
  have hj1 : sint.nat (jl - W64 1) = sint.nat jl - 1 := by word
  have hjdx : (sint.Z (jl - W64 1)).toNat = sint.nat jl - 1 := hj1
  rw [hj1] at Hy1_lookup
  slice_index_if
  wp_apply wp_load_slice_index data (sint.Z jl) xs3 _ y0 (by word) $$ [Hxs] with Hxs
  · iframe Hxs; ipureintro; exact Hy0_lookup
  slice_index_if
  wp_apply wp_load_slice_index data (sint.Z (jl - W64 1)) xs3 _ y1 (by word) $$ [Hxs]
    with Hxs
  · iframe Hxs; ipureintro; rw [hjdx]; exact Hy1_lookup
  wp_apply ins_wp_cmpOn P R cmp_code $$ [] with %r' %Hr'
  · isplitl []; · iexact Hcmp
    ipureintro; exact ⟨onLookup HP (by assumption) Hy0_lookup, onLookup HP (by assumption) Hy1_lookup⟩
  by_cases hc' : sint.Z r' < sint.Z (W64 0)
  case neg =>
    -- break
    simp only [hc', decide_false, Bool.not_false]
    cleanup_bool_decide
    wp_auto
    wp_for_post
    isplitl []
    · itrivial
    iexists xs3
    iframe
    ipureintro
    refine ⟨Hperm3, ?_, Houtside3⟩
    rw [← hsi]
    by_cases hja : sint.nat jl = sint.nat a
    · exact insBr_done_a R _ _ _ _ HsortedBr hja
    · exact insBr_done_cmp R _ _ _ _ _ _ HsortedBr (by word) (by word) Hy0_lookup Hy1_lookup
        (fun h => hc' (Hr'.2 h))
  simp only [hc', _root_.decide_true, Bool.not_true]
  cleanup_bool_decide
  wp_auto
  have hRy := Hr'.1 hc'
  have hja : sint.nat a < sint.nat jl := by
    by_cases hja : sint.nat jl = sint.nat a
    · exfalso
      rw [hja] at Hy0_lookup Hy1_lookup
      exact header_contra R _ _ _ _ _ Header2' (by word) (by word) Hy0_lookup Hy1_lookup hRy
    · word
  slice_index_if
  wp_auto
  slice_index_if
  wp_auto
  slice_index_if
  wp_apply wp_load_slice_index data (sint.Z (jl - W64 1)) xs3 _ y1 (by word) $$ [Hxs]
    with Hxs
  · iframe Hxs; ipureintro; rw [hjdx]; exact Hy1_lookup
  slice_index_if
  wp_apply wp_load_slice_index data (sint.Z jl) xs3 _ y0 (by word) $$ [Hxs] with Hxs
  · iframe Hxs; ipureintro; exact Hy0_lookup
  wp_pures
  wp_apply wp_store_slice_index data (sint.Z jl) xs3 y1 $$ [Hxs] with Hxs
  · iframe Hxs; ipureintro; word
  wp_pures
  wp_apply wp_store_slice_index data (sint.Z (jl - W64 1)) _ y0 $$ [Hxs] with Hxs
  · iframe Hxs; ipureintro; simp only [List.length_set]; word
  wp_for_post
  iframe
  iexists (jl - W64 1), _
  iframe
  ipureintro
  rw [hjdx, show (sint.Z jl).toNat = sint.nat jl from rfl, hj1]
  refine ⟨⟨by word, by word⟩, ?_, ?_, ?_⟩
  · exact Hperm3.trans (swap_perm _ _ _ _ _ Hy1_lookup Hy0_lookup)
  · exact insBr_swap R _ _ _ _ _ _ HsortedBr hja (by word) Hy0_lookup Hy1_lookup hRy
  · exact outsideSame_trans _ _ _ _ _ Houtside3
      (outsideSame_swap _ _ _ _ _ _ _ ⟨by word, by word⟩ ⟨by word, by word⟩)

omit package_sem [StrictWeakOrder R] in
/-- The loop of `partialInsertionSortCmpFunc` that shifts the greater element
`data[i]` to the right (a separate theorem, so that it elaborates in parallel). -/
theorem ins_wp_shift_rightOn (data : GoSlice) (a b i_val : w64) (cmp_code : GoFunc)
    (xs : List E) (cmp_ptr b_ptr data_ptr j_ptr : Loc) (Φ : val → IProp GF)
    (Hab_bound : 0 ≤ sint.Z a ∧ sint.Z a < sint.Z b ∧ sint.Z b ≤ xs.length ∧ xs.length ≤ 2 ^ 62)
    (Hlen : xs.length = sint.nat data.len ∧ 0 ≤ sint.Z data.len)
    (irange : sint.Z a + 1 ≤ sint.Z i_val ∧ sint.Z i_val ≤ sint.Z b)
    (HP : ∀ x ∈ xs, P x) :
    ⊢ cmpImplementsOn P R cmp_code -∗ cmp_ptr ↦ cmp_code -∗ b_ptr ↦ b -∗ data_ptr ↦ data -∗
      (∃ (jr : w64) (xs4 : List E),
        "jr" ∷ j_ptr ↦ jr ∗
        "Hxs" ∷ data ↦* xs4 ∗
        "%jrange" ∷ ⌜sint.Z i_val < sint.Z jr ∧ sint.Z jr ≤ sint.Z b⌝ ∗
        "%Hperm4" ∷ ⌜xs ≡ₚ xs4⌝ ∗
        "%Hsorted4" ∷ ⌜IsSortedSeg R xs4 (sint.nat a) (sint.nat i_val)⌝ ∗
        "%Houtside4" ∷ ⌜OutsideSame xs xs4 (sint.nat a) (sint.nat b)⌝ : IProp GF) -∗
      (∀ xs4 : List E, data ↦* xs4 ∗ cmp_ptr ↦ cmp_code ∗ b_ptr ↦ b ∗ data_ptr ↦ data ∗
        ⌜xs ≡ₚ xs4 ∧ IsSortedSeg R xs4 (sint.nat a) (sint.nat i_val) ∧
          OutsideSame xs xs4 (sint.nat a) (sint.nat b)⌝ -∗ Φ executeVal) -∗
      WP (((doFor glv(λ: <>, ![go.int] #j_ptr <⟨go.int⟩ ![go.int] #b_ptr))
        glv(λ: <>,
            (if:
                (Convert go.untypedBool go.bool)
                  ((GoUnOp GoNot go.bool)
                    ((let: "$a0" := ![Et] ((IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #j_ptr)) in
                        let: "$a1" :=
                          ![Et]
                            ((IndexRef Et.SliceType)
                              (![Et.SliceType] #data_ptr, ![go.int] #j_ptr -⟨go.int⟩ #(W64 1))) in
                          (![go.FunctionType (go.Signature [Et, Et] false [go.int])] #cmp_ptr "$a0") "$a1") <⟨go.int⟩
                      #(W64 0))) then
                doBreak #() else do: #()) ;;;
              let: "$l0" := (IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #j_ptr) in
                let: "$l1" := (IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #j_ptr -⟨go.int⟩ #(W64 1)) in
                  let: "$r0" := ![Et] ((IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #j_ptr -⟨go.int⟩ #(W64 1))) in
                    let: "$r1" := ![Et] ((IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #j_ptr)) in
                      do: "$l0" <-[Et] "$r0" ;;; do: "$l1" <-[Et] "$r1"))
      glv(λ: <>, do: #j_ptr <-[go.int] ![go.int] #j_ptr +⟨go.int⟩ #(W64 1))) {{ Φ }} := by
  iintro #Hcmp cmp b data HRt HΦ
  wp_for HRt
  have hlen4 := Hperm4.length_eq
  wp_if_destruct
  · list_elem xs4 (sint.nat jr) as y0
    list_elem xs4 (sint.nat (jr - W64 1)) as y1
    have hj1 : sint.nat (jr - W64 1) = sint.nat jr - 1 := by word
    have hjdx : (sint.Z (jr - W64 1)).toNat = sint.nat jr - 1 := hj1
    rw [hj1] at Hy1_lookup
    slice_index_if
    wp_apply wp_load_slice_index data (sint.Z jr) xs4 _ y0 (by word) $$ [Hxs] with Hxs
    · iframe Hxs; ipureintro; exact Hy0_lookup
    slice_index_if
    wp_apply wp_load_slice_index data (sint.Z (jr - W64 1)) xs4 _ y1 (by word) $$ [Hxs]
      with Hxs
    · iframe Hxs; ipureintro; rw [hjdx]; exact Hy1_lookup
    wp_apply ins_wp_cmpOn P R cmp_code $$ [] with %r' %Hr'
    · isplitl []; · iexact Hcmp
      ipureintro; exact ⟨onLookup HP (by assumption) Hy0_lookup, onLookup HP (by assumption) Hy1_lookup⟩
    by_cases hc' : sint.Z r' < sint.Z (W64 0)
    case neg =>
      -- break
      simp only [hc', decide_false, Bool.not_false]
      cleanup_bool_decide
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
      ipureintro
      exact ⟨Hperm4, Hsorted4, Houtside4⟩
    simp only [hc', _root_.decide_true, Bool.not_true]
    cleanup_bool_decide
    wp_auto
    slice_index_if
    wp_auto
    slice_index_if
    wp_auto
    slice_index_if
    wp_apply wp_load_slice_index data (sint.Z (jr - W64 1)) xs4 _ y1 (by word) $$ [Hxs]
      with Hxs
    · iframe Hxs; ipureintro; rw [hjdx]; exact Hy1_lookup
    slice_index_if
    wp_apply wp_load_slice_index data (sint.Z jr) xs4 _ y0 (by word) $$ [Hxs] with Hxs
    · iframe Hxs; ipureintro; exact Hy0_lookup
    wp_pures
    wp_apply wp_store_slice_index data (sint.Z jr) xs4 y1 $$ [Hxs] with Hxs
    · iframe Hxs; ipureintro; word
    wp_pures
    wp_apply wp_store_slice_index data (sint.Z (jr - W64 1)) _ y0 $$ [Hxs] with Hxs
    · iframe Hxs; ipureintro; simp only [List.length_set]; word
    wp_for_post
    iframe
    iexists (jr + W64 1), _
    iframe
    ipureintro
    rw [hjdx, show (sint.Z jr).toNat = sint.nat jr from rfl]
    refine ⟨⟨by word, by word⟩, ?_, ?_, ?_⟩
    · exact Hperm4.trans (swap_perm _ _ _ _ _ Hy1_lookup Hy0_lookup)
    · exact isSortedSeg_swap_hi R _ _ _ _ _ _ _ Hsorted4 (by word) (by word)
    · exact outsideSame_trans _ _ _ _ _ Houtside4
        (outsideSame_swap _ _ _ _ _ _ _ ⟨by word, by word⟩ ⟨by word, by word⟩)
  · iapply HΦ
    iframe
    ipureintro
    exact ⟨Hperm4, Hsorted4, Houtside4⟩

/-- The first inner loop of `partitionCmpFunc`
(`for i <= j && cmp(data[i], data[a]) < 0 { i++ }`), which the Go code contains twice. -/
theorem wp_part_loop1On (data : GoSlice) (a b : w64) (xp : E) (xs : List E)
    (i_ptr j_ptr data_ptr a_ptr cmp_ptr : Loc) (cmp_code : GoFunc)
    (Hab_bound : 0 ≤ sint.Z a ∧ sint.Z a < sint.Z b ∧ sint.Z b ≤ xs.length ∧ xs.length ≤ 2 ^ 62)
    (Hlen : xs.length = sint.nat data.len ∧ 0 ≤ sint.Z data.len)
    (HP : ∀ x ∈ xs, P x) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.slices -∗ cmpImplementsOn P R cmp_code -∗
      a_ptr ↦□ a -∗ data_ptr ↦□ data -∗ cmp_ptr ↦□ cmp_code -∗
      partInv R data a b xp xs i_ptr j_ptr false false -∗
      WP (App (App (App (Val doFor)
          (Val glv(λ: <>,
            if: ![go.int] #i_ptr ≤⟨go.int⟩ ![go.int] #j_ptr then
              (let: "$a0" :=
                  ![Et] ((IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #i_ptr)) in
                let: "$a1" :=
                  ![Et] ((IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #a_ptr)) in
                  (![go.FunctionType (go.Signature [Et, Et] false [go.int])] #cmp_ptr "$a0")
                    "$a1") <⟨go.int⟩
                #(W64 0) else
              #false)))
          (Val glv(λ: <>, do: #i_ptr <-[go.int] ![go.int] #i_ptr +⟨go.int⟩ #(W64 1))))
          (Val glv(λ: <>, #())))
      {{ fun v => iprop(⌜v = executeVal⌝ ∗
        partInv R data a b xp xs i_ptr j_ptr true false) }} := by
  iintro #Hpkg #Hcmp #a #data #cmp HI
  unfold cmpImplementsOn
  unfold partInv
  wp_for HI
  have Hlen2 := HPerm1.length_eq
  wp_if_destruct
  · list_elem xs1 (sint.nat i_val) as xi
    slice_index_if
    wp_apply wp_load_slice_index data (sint.Z i_val) xs1 _ xi (by omega) $$ [Hxs] with Hxs
    · iframe Hxs; ipureintro; exact Hxi_lookup
    slice_index_if
    wp_apply wp_load_slice_index data (sint.Z a) xs1 _ xp (by omega) $$ [Hxs] with Hxs
    · iframe Hxs; ipureintro; exact Hpivot
    wp_apply Hcmp $$ [] with %r %Hr
    · ipureintro; exact ⟨onLookup HP (by assumption) Hxi_lookup, onLookup HP (by assumption) Hpivot⟩
    wp_if_destruct
    · have hP := dec_val_true Hif
      wp_for_post
      iframe
      iexists xs1, (i_val + W64 1), j_val
      iframe
      ipureintro
      refine ⟨by word, ?_, Hpivot, HPerm1, Houtside1, fun h => h.elim, fun h => h.elim⟩
      rw [show sint.nat (i_val + W64 1) = sint.nat i_val + 1 by word]
      exact isPartitionedPre_advance_left R _ _ _ _ _ xp xi Hpart Hpivot Hxi_lookup
        (R_antisym R _ _ (Hr.1 (by word)))
    · have hP := dec_val_false Hif
      simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte]
      isplitl []
      · itrivial
      iexists xs1, i_val, j_val
      iframe
      ipureintro
      refine ⟨ij_bound, Hpart, Hpivot, HPerm1, Houtside1, fun _ => Or.inr ?_, fun h => h.elim⟩
      intro xi' hxi'
      rw [Hxi_lookup] at hxi'; cases hxi'
      exact fun h => hP (by have := Hr.2 h; word)
  · isplitl []
    · itrivial
    iexists xs1, i_val, j_val
    iframe
    ipureintro
    exact ⟨ij_bound, Hpart, Hpivot, HPerm1, Houtside1, fun _ => Or.inl (by omega),
      fun h => h.elim⟩

/-- The second inner loop of `partitionCmpFunc`
(`for i <= j && !(cmp(data[j], data[a]) < 0) { j-- }`), which the Go code contains twice. -/
theorem wp_part_loop2On (data : GoSlice) (a b : w64) (xp : E) (xs : List E)
    (i_ptr j_ptr data_ptr a_ptr cmp_ptr : Loc) (cmp_code : GoFunc)
    (Hab_bound : 0 ≤ sint.Z a ∧ sint.Z a < sint.Z b ∧ sint.Z b ≤ xs.length ∧ xs.length ≤ 2 ^ 62)
    (Hlen : xs.length = sint.nat data.len ∧ 0 ≤ sint.Z data.len)
    (HP : ∀ x ∈ xs, P x) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.slices -∗ cmpImplementsOn P R cmp_code -∗
      a_ptr ↦□ a -∗ data_ptr ↦□ data -∗ cmp_ptr ↦□ cmp_code -∗
      partInv R data a b xp xs i_ptr j_ptr true false -∗
      WP (App (App (App (Val doFor)
          (Val glv(λ: <>,
            if: ![go.int] #i_ptr ≤⟨go.int⟩ ![go.int] #j_ptr then
              (GoUnOp GoNot go.bool)
                ((let: "$a0" :=
                    ![Et] ((IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #j_ptr)) in
                    let: "$a1" :=
                      ![Et] ((IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #a_ptr)) in
                      (![go.FunctionType (go.Signature [Et, Et] false [go.int])] #cmp_ptr "$a0")
                        "$a1") <⟨go.int⟩
                  #(W64 0)) else
              #false)))
          (Val glv(λ: <>, do: #j_ptr <-[go.int] ![go.int] #j_ptr -⟨go.int⟩ #(W64 1))))
          (Val glv(λ: <>, #())))
      {{ fun v => iprop(⌜v = executeVal⌝ ∗
        partInv R data a b xp xs i_ptr j_ptr true true) }} := by
  iintro #Hpkg #Hcmp #a #data #cmp HI
  unfold cmpImplementsOn
  unfold partInv
  wp_for HI
  have Hlen2 := HPerm1.length_eq
  wp_if_destruct
  · list_elem xs1 (sint.nat j_val) as xj
    slice_index_if
    wp_apply wp_load_slice_index data (sint.Z j_val) xs1 _ xj (by omega) $$ [Hxs] with Hxs
    · iframe Hxs; ipureintro; exact Hxj_lookup
    slice_index_if
    wp_apply wp_load_slice_index data (sint.Z a) xs1 _ xp (by omega) $$ [Hxs] with Hxs
    · iframe Hxs; ipureintro; exact Hpivot
    wp_apply Hcmp $$ [] with %r %Hr
    · ipureintro; exact ⟨onLookup HP (by assumption) Hxj_lookup, onLookup HP (by assumption) Hpivot⟩
    by_cases hP : sint.Z r < sint.Z (W64 0)
    · -- `data[j] < data[a]`: exit
      simp only [hP, decide_true, Bool.not_true]
      cleanup_bool_decide
      wp_pures
      isplitl []
      · itrivial
      iexists xs1, i_val, j_val
      iframe
      ipureintro
      refine ⟨ij_bound, Hpart, Hpivot, HPerm1, Houtside1, fun _ => HBr1 rfl, fun _ => Or.inr ?_⟩
      intro xj' hxj'
      rw [Hxj_lookup] at hxj'; cases hxj'
      exact R_antisym R _ _ (Hr.1 (by word))
    · simp only [hP, decide_false, Bool.not_false]
      cleanup_bool_decide
      wp_auto
      wp_for_post
      iframe
      iexists xs1, i_val, (j_val - W64 1)
      iframe
      ipureintro
      refine ⟨by word, ?_, Hpivot, HPerm1, Houtside1, fun _ => ?_, fun h => h.elim⟩
      · rw [show sint.nat (j_val - W64 1) = sint.nat j_val - 1 by word]
        exact isPartitionedPre_advance_right R _ _ _ _ _ xp xj Hpart Hpivot Hxj_lookup
          (fun h => hP (by have := Hr.2 h; word))
      · rcases HBr1 rfl with h | h
        · left; word
        · right; exact h
  · isplitl []
    · itrivial
    iexists xs1, i_val, j_val
    iframe
    ipureintro
    exact ⟨ij_bound, Hpart, Hpivot, HPerm1, Houtside1, fun _ => HBr1 rfl,
      fun _ => Or.inl (by omega)⟩

omit package_sem in
/-- The first inner loop of `partitionEqualCmpFunc` (`for i <= j && !less(data[a], data[i]) { i++ }`). -/
theorem wp_peq_loop1On (data : GoSlice) (a b : w64) (xp : E) (xs : List E)
    (i_ptr j_ptr data_ptr a_ptr cmp_ptr : Loc) (cmp_code : GoFunc)
    (Hab_bound : 0 ≤ sint.Z a ∧ sint.Z a < sint.Z b ∧ sint.Z b ≤ xs.length ∧ xs.length ≤ 2 ^ 62)
    (Hlen : xs.length = sint.nat data.len ∧ 0 ≤ sint.Z data.len)
    (HP : ∀ x ∈ xs, P x) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.slices -∗ cmpImplementsOn P R cmp_code -∗
      a_ptr ↦□ a -∗ data_ptr ↦□ data -∗ cmp_ptr ↦□ cmp_code -∗
      peqInv R data a b xp xs i_ptr j_ptr false false -∗
      WP (App (App (App (Val doFor)
          (Val glv(λ: <>,
            if: ![go.int] #i_ptr ≤⟨go.int⟩ ![go.int] #j_ptr then
              (GoUnOp GoNot go.bool)
                ((let: "$a0" :=
                    ![Et] ((IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #a_ptr)) in
                    let: "$a1" :=
                      ![Et] ((IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #i_ptr)) in
                      (![go.FunctionType (go.Signature [Et, Et] false [go.int])] #cmp_ptr "$a0")
                        "$a1") <⟨go.int⟩
                  #(W64 0)) else
              #false)))
          (Val glv(λ: <>, do: #i_ptr <-[go.int] ![go.int] #i_ptr +⟨go.int⟩ #(W64 1))))
          (Val glv(λ: <>, #())))
      {{ fun v => iprop(⌜v = executeVal⌝ ∗
        peqInv R data a b xp xs i_ptr j_ptr true false) }} := by
  iintro #Hpkg #Hcmp #a #data #cmp HI
  unfold cmpImplementsOn
  unfold peqInv
  wp_for HI
  have Hlen2 := HPerm1.length_eq
  wp_if_destruct
  · list_elem xs1 (sint.nat i_val) as xi
    slice_index_if
    wp_apply wp_load_slice_index data (sint.Z a) xs1 _ xp (by omega) $$ [Hxs] with Hxs
    · iframe Hxs; ipureintro; exact Hpivot
    slice_index_if
    wp_apply wp_load_slice_index data (sint.Z i_val) xs1 _ xi (by omega) $$ [Hxs] with Hxs
    · iframe Hxs; ipureintro; exact Hxi_lookup
    wp_apply Hcmp $$ [] with %r %Hr
    · ipureintro; exact ⟨onLookup HP (by assumption) Hpivot, onLookup HP (by assumption) Hxi_lookup⟩
    by_cases hP : sint.Z r < sint.Z (W64 0)
    · -- `data[a] < data[i]`: exit
      simp only [hP, decide_true, Bool.not_true]
      cleanup_bool_decide
      wp_pures
      isplitl []
      · itrivial
      iexists xs1, i_val, j_val
      iframe
      ipureintro
      refine ⟨ij_bound, Hsorted, Hpivot, Hmin, HPerm1, Houtside1, fun _ => Or.inr ?_, nofun⟩
      intro xi' hxi'
      rw [Hxi_lookup] at hxi'; cases hxi'
      exact R_antisym R _ _ (Hr.1 (by word))
    · simp only [hP, decide_false, Bool.not_false]
      cleanup_bool_decide
      wp_auto
      wp_for_post
      iframe
      iexists xs1, (i_val + W64 1), j_val
      iframe
      ipureintro
      refine ⟨by word, ?_, Hpivot, Hmin, HPerm1, Houtside1, nofun, nofun⟩
      rw [show sint.nat (i_val + W64 1) = sint.nat i_val + 1 by word]
      exact isEqSeg_extend R xs1 _ _ xp xi Hpivot Hsorted Hxi_lookup
        ⟨Hmin xp _ xi ⟨by word, by word⟩ Hpivot Hxi_lookup,
         fun h => hP (by have := Hr.2 h; word)⟩
  · isplitl []
    · itrivial
    iexists xs1, i_val, j_val
    iframe
    ipureintro
    exact ⟨ij_bound, Hsorted, Hpivot, Hmin, HPerm1, Houtside1, fun _ => Or.inl (by omega),
      nofun⟩

omit package_sem [StrictWeakOrder R] in
/-- The second inner loop of `partitionEqualCmpFunc` (`for i <= j && less(data[a], data[j]) { j-- }`). -/
theorem wp_peq_loop2On (data : GoSlice) (a b : w64) (xp : E) (xs : List E)
    (i_ptr j_ptr data_ptr a_ptr cmp_ptr : Loc) (cmp_code : GoFunc)
    (Hab_bound : 0 ≤ sint.Z a ∧ sint.Z a < sint.Z b ∧ sint.Z b ≤ xs.length ∧ xs.length ≤ 2 ^ 62)
    (Hlen : xs.length = sint.nat data.len ∧ 0 ≤ sint.Z data.len)
    (HP : ∀ x ∈ xs, P x) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.slices -∗ cmpImplementsOn P R cmp_code -∗
      a_ptr ↦□ a -∗ data_ptr ↦□ data -∗ cmp_ptr ↦□ cmp_code -∗
      peqInv R data a b xp xs i_ptr j_ptr true false -∗
      WP (App (App (App (Val doFor)
          (Val glv(λ: <>,
            if: ![go.int] #i_ptr ≤⟨go.int⟩ ![go.int] #j_ptr then
              (let: "$a0" :=
                  ![Et] ((IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #a_ptr)) in
                let: "$a1" :=
                  ![Et] ((IndexRef Et.SliceType) (![Et.SliceType] #data_ptr, ![go.int] #j_ptr)) in
                  (![go.FunctionType (go.Signature [Et, Et] false [go.int])] #cmp_ptr "$a0")
                    "$a1") <⟨go.int⟩
                #(W64 0) else
              #false)))
          (Val glv(λ: <>, do: #j_ptr <-[go.int] ![go.int] #j_ptr -⟨go.int⟩ #(W64 1))))
          (Val glv(λ: <>, #())))
      {{ fun v => iprop(⌜v = executeVal⌝ ∗
        peqInv R data a b xp xs i_ptr j_ptr true true) }} := by
  iintro #Hpkg #Hcmp #a #data #cmp HI
  unfold cmpImplementsOn
  unfold peqInv
  wp_for HI
  have Hlen2 := HPerm1.length_eq
  wp_if_destruct
  · list_elem xs1 (sint.nat j_val) as xj
    slice_index_if
    wp_apply wp_load_slice_index data (sint.Z a) xs1 _ xp (by omega) $$ [Hxs] with Hxs
    · iframe Hxs; ipureintro; exact Hpivot
    slice_index_if
    wp_apply wp_load_slice_index data (sint.Z j_val) xs1 _ xj (by omega) $$ [Hxs] with Hxs
    · iframe Hxs; ipureintro; exact Hxj_lookup
    wp_apply Hcmp $$ [] with %r %Hr
    · ipureintro; exact ⟨onLookup HP (by assumption) Hpivot, onLookup HP (by assumption) Hxj_lookup⟩
    wp_if_destruct
    · have hP := dec_val_true Hif
      wp_for_post
      iframe
      iexists xs1, i_val, (j_val - W64 1)
      iframe
      ipureintro
      refine ⟨by word, Hsorted, Hpivot, Hmin, HPerm1, Houtside1, fun _ => ?_, nofun⟩
      rcases HBr1 rfl with h | h
      · left; word
      · right; exact h
    · have hP := dec_val_false Hif
      simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte]
      isplitl []
      · itrivial
      iexists xs1, i_val, j_val
      iframe
      ipureintro
      refine ⟨ij_bound, Hsorted, Hpivot, Hmin, HPerm1, Houtside1, fun _ => HBr1 rfl,
        fun _ => Or.inr ?_⟩
      intro xj' hxj'
      rw [Hxj_lookup] at hxj'; cases hxj'
      exact fun h => hP (by have := Hr.2 h; word)
  · isplitl []
    · itrivial
    iexists xs1, i_val, j_val
    iframe
    ipureintro
    exact ⟨ij_bound, Hsorted, Hpivot, Hmin, HPerm1, Houtside1, fun _ => HBr1 rfl,
      fun _ => Or.inl (by omega)⟩

end proof

end slices

end Perennial

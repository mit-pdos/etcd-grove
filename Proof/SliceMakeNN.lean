/- Lean-first (no Rocq counterpart).

# `make` gives a non-nil slice

`make([]T, len, cap)` is never the nil slice: at capacity `0` its pointer is `GoPrealloc`'s, which is
not null (gc's `zerobase`), else its capacity is not `0`. Perennial's `wp_slice_make3`/`wp_slice_make2`
do not say so; `wp_slice_make3_nn`/`wp_slice_make2_nn` are them with `sl ≠ slice.nil`, the first
re-proved from Perennial's `wp_slice_make3` (copied, the post extended). Needed where a slice's
nil-ness is observable (`json.Marshal` writes a nil slice as `null`, an empty one as `[]`: B3,
`membership.memberAt`'s `peerNil`); proposed for Perennial (`notes/perennial-changes.md`, "`make`'s
slice is not nil").
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Golang.Theory

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [preSem : go.PreSemantics]
variable {s : Stuckness} {E : CoPset}
variable {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]

theorem wp_slice_make3_nn {st t : go.GoType} [st ↓u go.SliceType t] [IntoValTyped (GF := GF) V t]
    (len cap : w64) (hle : 0 ≤ sint.Z len ∧ sint.Z len ≤ sint.Z cap) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.make3 [st])) (Val #len)) (Val #cap)) @ s; E
    {{ (sl : GoSlice), RET #sl;
        sl ↦* (List.replicate (sint.nat len) (zero_val V)) ∗
        ownSliceCapZero V sl (DFrac.own 1) ∗ ⌜sl.cap = cap ∧ sl ≠ slice.nil⌝ }} := by
  wp_start
  wp_if_destruct
  · exfalso; omega
  wp_if_destruct
  · exfalso; word
  wp_if_destruct
  · -- cap = 0 case: an arbitrary non-null address with no cells
    wp_apply wp_GoPrealloc as %p %hnn
    have hlen : len = W64 0 := by word
    subst hlen
    iapply HΦ
    isplitl []
    · have : sint.nat (W64 0) = 0 := rfl
      rw [this, List.replicate_zero]
      iapply ownSlice_empty _ _ (by rfl) (by word)
      iapply array_empty _ _ hnn
    isplitl []
    · iapply ownSliceCapZero_empty _ _ rfl (by word)
    · ipureintro
      exact ⟨rfl, fun h => hnn ((slice_mk_eq_nil _ _ _).1 h).1⟩
  · iapply HΦ
    have hz : (zero_val (GoArray V (sint.Z cap))).arr =
        List.replicate (sint.Z cap).toNat (zero_val V) := rfl
    have e := array_split (GF := GF) len p_ptr (DFrac.own 1) _ (zero_val (GoArray V (sint.Z cap)))
      ⟨by omega, by omega⟩
    rw [hz, List.take_replicate, List.drop_replicate,
      show min (sint.nat len) (sint.Z cap).toNat = sint.nat len by word,
      show (sint.Z cap).toNat - sint.nat len = sint.nat (cap - len) by word,
      show sint.Z cap - sint.Z len = sint.Z (cap - len) by word] at e
    icases e.1 $$ p with ⟨Hsl, Hcap⟩
    rw [ownSliceCapZero_unseal]; unfold ownSliceCapZeroDef
    simp only [slice.slice, sliceIndexRef]
    rw [ownSlice_unseal]; unfold ownSliceDef
    isplitl [Hsl]
    · iright; iframe Hsl; ipureintro; try dsimp only
      omega
    isplitl [Hcap]
    · isplitl []
      · ipureintro; try dsimp only
        omega
      iright
      isplitl [Hcap]
      · iexact Hcap
      · ipureintro; exact Int.le_refl _
    · ipureintro
      refine ⟨by first | rfl | trivial, fun h => ?_⟩
      have hc : cap = W64 0 := congrArg (fun s : GoSlice => s.cap) h
      exact Hif (by first | exact hc | (subst hc; rfl) | (subst hc; decide))

/-- `make([]T, len)` (`wp_slice_make2`), not the nil slice. -/
theorem wp_slice_make2_nn {st t : go.GoType} [st ↓u go.SliceType t] [IntoValTyped (GF := GF) V t]
    (len : w64) :
    {{ (⌜0 ≤ sint.Z len⌝ : IProp GF) }}
      (App (Val #(functions go.make2 [st])) (Val #len)) @ s; E
    {{ (sl : GoSlice), RET #sl;
        sl ↦* (List.replicate (sint.nat len) (zero_val V)) ∗ ownSliceCap V sl (DFrac.own 1) ∗
        ⌜sl ≠ slice.nil⌝ }} := by
  wp_start as %Hlen
  wp_apply wp_slice_make3_nn len len ⟨Hlen, Int.le_refl _⟩ as %sl ⟨Hsl, Hcap, %Hnn⟩
  iapply HΦ
  iframe
  ipureintro; exact Hnn.2

end wps

end Perennial

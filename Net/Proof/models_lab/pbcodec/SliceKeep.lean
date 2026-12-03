/-
**What an append keeps of its input slice** (#37 stage S3c2; Lean-first): `sliceKeep b b'`, that the
slice `b'` an append chain returned from `b` is `b[0:N]` (the same array, from `b`'s start, with
`b`'s capacity: every append in place), or that `b`'s array (some contents) and capacity are owned
again and the result does not fit `b`'s capacity (some append reallocated, which Go's `append` does
only when the result does not fit: `sliceKeep_fit`; and Go's `append` never writes to the array it copies from, nor does
any later step of the chain write to `b`'s array once it is left). What
`proto.MarshalAppendCachedRecord.spec`'s in-place clause needs of the generated `PbModelAppend` and the
`pbcodec` helpers it calls (`notes/decisions.md`, "stage S3c2").

`wp_slice_append_keep` is Perennial's `wp_slice_append_undo` with this post (it is a fact about
Perennial's `append`: `notes/perennial-changes.md`, 2026-12-02, proposed there; local until then).
-/
module

public import Perennial.Golang.Theory.Slice

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [preSem : go.PreSemantics]
variable {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]

/-- **`b'` is `b[0:N]`, or `b`'s array is owned again** (see the file header). -/
def sliceKeep (V : Type) [ZeroVal V] [TypedPointsto (GF := GF) V] (b b' : GoSlice) : IProp GF :=
  iprop(⌜∃ N : w64, b' = slice.slice b V (W64 0) N ∧ sint.Z b.len ≤ sint.Z N ∧
      sint.Z N ≤ sint.Z b.cap⌝ ∨
    ⌜sint.Z b.len ≤ sint.Z b.cap ∧ sint.Z b.cap < sint.Z b'.len⌝ ∗
      ∃ ys : List V, b ↦* ys ∗ ownSliceCap V b (DFrac.own 1))

theorem sliceKeep_refl (b : GoSlice) (h : 0 ≤ sint.Z b.len ∧ sint.Z b.len ≤ sint.Z b.cap) :
    ⊢ sliceKeep (GF := GF) V b b := by
  unfold sliceKeep
  ileft
  ipureintro
  exact ⟨b.len, slice_slice_trivial b, Int.le_refl _, h.2⟩

include preSem in
/-- Two steps of a chain: `b1` from `b`, `b2` from `b1`. -/
theorem sliceKeep_trans (b b1 b2 : GoSlice) (hb : 0 ≤ sint.Z b.len) :
    sliceKeep (GF := GF) V b b1 ∗ sliceKeep V b1 b2 ⊢ sliceKeep V b b2 := by
  unfold sliceKeep
  iintro ⟨(%H1 | H1), H2⟩
  · obtain ⟨N1, rfl, h1, h1'⟩ := H1
    icases H2 with (%H2 | ⟨%Hg2, %ys, Hs, Hcap⟩)
    · obtain ⟨N2, rfl, h2, h2'⟩ := H2
      ileft
      ipureintro
      simp only [slice.slice] at h2 h2'
      refine ⟨N2, ?_, by word, by word⟩
      rw [slice_slice b (W64 0) N1 (W64 0) N2 ⟨by decide, by decide⟩]
      congr 1; word
    · iright
      isplitr
      · ipureintro
        simp only [slice.slice] at Hg2
        constructor <;> word
      ihave %Hlen := ownSlice_len _ _ _ $$ Hs
      have hl : (ys.take (sint.nat b.len)).length = sint.nat b.len := by
        rw [List.length_take]; simp only [slice.slice] at Hlen
        have : sint.nat b.len ≤ ys.length := by rw [Hlen.1]; word
        omega
      iexists ys.take (sint.nat b.len)
      iapply ownSlice_append_undo_in_place b (ys.take (sint.nat b.len)) (ys.drop (sint.nat b.len)) N1
        ⟨hb, h1, h1'⟩ hl
      rw [List.take_append_drop]
      iframe
  · icases H1 with ⟨%Hg1, H1⟩
    iright
    icases H2 with (%H2 | ⟨%Hg2, -⟩)
    · obtain ⟨N2, rfl, h2, h2'⟩ := H2
      isplitr
      · ipureintro
        simp only [slice.slice]
        constructor <;> word
      iexact H1
    · isplitr
      · ipureintro
        constructor <;> omega
      iexact H1

include preSem in
/-- The in-place case's pure content: the same array and capacity. -/
theorem sliceKeep_ptr (b b' : GoSlice) :
    sliceKeep (GF := GF) V b b' ⊢
      ⌜b'.ptr = b.ptr ∧ b'.cap = b.cap⌝ ∨ ∃ ys : List V, b ↦* ys ∗ ownSliceCap V b (DFrac.own 1) := by
  unfold sliceKeep
  iintro (%H | H)
  · obtain ⟨N, rfl, -, -⟩ := H
    ileft
    ipureintro
    simp only [slice.slice, sliceIndexRef]
    refine ⟨?_, by word⟩
    have : sint.Z (W64 0) = 0 := rfl
    rw [this, go.arrayIndexRef_0]
  · iright
    icases H with ⟨-, H⟩
    iexact H

include preSem in
/-- **An append chain whose result fits `b`'s capacity was in place**: the same array and
capacity (the grow case has `cap b < len b'`). -/
theorem sliceKeep_fit (b b' : GoSlice) (h : sint.Z b'.len ≤ sint.Z b.cap) :
    sliceKeep (GF := GF) V b b' ⊢ ⌜b'.ptr = b.ptr ∧ b'.cap = b.cap⌝ := by
  unfold sliceKeep
  iintro (%H | ⟨%H, -⟩)
  · obtain ⟨N, rfl, -, -⟩ := H
    ipureintro
    simp only [slice.slice, sliceIndexRef]
    refine ⟨?_, by word⟩
    have : sint.Z (W64 0) = 0 := rfl
    rw [this, go.arrayIndexRef_0]
  · exfalso; omega

end defs

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [preSem : go.PreSemantics]
variable {s : Stuckness} {E : CoPset}
variable {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]

/-- **`append(sl, sl2)`, keeping `sl`** (Perennial's `wp_slice_append_undo` with `sliceKeep`): in
place, the result is `sl[0:len(sl)+len(sl2)]`; else `sl` and its capacity come back unchanged. -/
theorem wp_slice_append_keep {st t : go.GoType} [st ↓u go.SliceType t]
    [IntoValTyped (GF := GF) V t]
    (sl : GoSlice) (vs : List V) (sl2 : GoSlice) (vs' : List V) (dq : DFrac) :
    {{ (sl ↦* vs ∗ ownSliceCap V sl (DFrac.own 1) ∗ sl2 ↦*{dq} vs' : IProp GF) }}
      (App (App (Val #(functions go.append [st])) (Val #sl)) (Val #sl2)) @ s; E
    {{ (s' : GoSlice), RET #s';
        s' ↦* (vs ++ vs') ∗ ownSliceCap V s' (DFrac.own 1) ∗ sl2 ↦*{dq} vs' ∗
        sliceKeep V sl s' }} := by
  wp_start_folded as ⟨Hs, Hcap, Hs2⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hlen2 := ownSlice_len _ _ _ $$ Hs2
  ihave %Hwf1 := ownSlice_wf _ _ _ $$ Hs
  by_cases hfit : sint.Z sl.len + sint.Z sl2.len ≤ sint.Z sl.cap
  · iapply wp_slice_append_fits sl sl2 _ ⟨Hlen.2, Hlen2.2⟩ hfit
    icases ownSliceCap_split (V := V) (sl.len + sl2.len) sl $$ [Hcap] with ⟨%vs'', Hs_new, Hcap⟩
    · iframe Hcap; ipureintro; constructor <;> word
    ihave %Hlen3 := ownSlice_len _ _ _ $$ Hs_new
    wp_apply +noauto wp_slice_copy _ _ sl2 vs' dq $$ [Hs_new Hs2] with %n ⟨%Hn, Hs_new, Hs2⟩
    · iframe Hs_new Hs2
    have hd : vs''.length = vs'.length := by
      rw [Hlen3.1]; simp only [slice.slice]; word
    rw [hd, List.take_length, List.drop_of_length_le (l := vs'') (i := vs'.length) (by omega),
      List.append_nil]
    isplitl []
    · ipureintro; exact isPanic_intoVal _
    imodintro
    iapply HΦ
    iframe Hs2
    isplitl [Hs Hs_new]
    · iapply ownSlice_combine sl.len sl _ vs vs' (W64 0) (sl.len + sl2.len)
        ⟨by word, by word, by word, by word⟩ $$ [Hs] Hs_new
      iapply (ownSlice_trivial_slice sl _ vs).1 $$ Hs
    isplitl [Hcap]
    · iapply ownSliceCap_slice_change_first sl sl.len (W64 0) (sl.len + sl2.len) _
        ⟨by word, by word, by word, by word, by word⟩ $$ Hcap
    · unfold sliceKeep
      ileft
      ipureintro
      exact ⟨sl.len + sl2.len, rfl, by word, by word⟩
  · iapply wp_slice_append_grow sl sl2 _ ⟨Hlen.2, Hlen2.2⟩ (by omega)
    iintro %nsl %Hoverflow Hnew Hnew_cap
    ihave %Hsl_len := ownSlice_len _ _ _ $$ Hnew
    simp only [List.length_replicate] at Hsl_len
    wp_apply wp_slice_copy nsl _ sl vs (DFrac.own 1) $$ [Hnew Hs] with %n' ⟨%Hn', Hnew, Hs⟩
    · iframe Hnew Hs
    isplitl []
    · ipureintro; exact isPanic_intoVal _
    icases (ownSlice_slice sl.len (sl.len + sl2.len) nsl _ _ ⟨by word, by word, by word⟩).1 $$ Hnew
      with ⟨Hnew1, Hnew2, _⟩
    wp_apply +noauto wp_slice_copy _ _ sl2 vs' dq $$ [Hnew2 Hs2] with %n'' ⟨%Hn'', Hnew2, Hs2⟩
    · iframe Hnew2 Hs2
    have hN : sint.nat (sl.len + sl2.len) = vs.length + vs'.length := by word
    have ha : (vs.take (List.replicate (sint.nat (sl.len + sl2.len)) (zero_val V)).length ++
        (List.replicate (sint.nat (sl.len + sl2.len)) (zero_val V)).drop vs.length).take
          (sint.nat sl.len) = vs := by
      rw [List.length_replicate, List.take_of_length_le (l := vs) (i := sint.nat (sl.len + sl2.len)) (by omega),
        show sint.nat sl.len = vs.length from Hlen.1.symm, List.take_left]
    have hb : (subslice (sint.nat sl.len) (sint.nat (sl.len + sl2.len))
        (vs.take (List.replicate (sint.nat (sl.len + sl2.len)) (zero_val V)).length ++
          (List.replicate (sint.nat (sl.len + sl2.len)) (zero_val V)).drop vs.length)).length =
        vs'.length := by
      simp only [subslice, List.length_drop, List.length_take, List.length_append,
        List.length_replicate]
      omega
    rw [ha, hb, List.take_length, List.drop_of_length_le (i := vs'.length) (by omega),
      List.append_nil]
    have hnl : nsl.len = sl.len + sl2.len := by word
    have hs : slice.slice nsl V (W64 0) (sl.len + sl2.len) = nsl := by
      rw [← hnl]; exact (slice_slice_trivial nsl).symm
    ihave H := ownSlice_combine sl.len nsl _ vs vs' (W64 0) (sl.len + sl2.len)
      ⟨by word, by word, by word, by word⟩ $$ Hnew1 Hnew2
    rw [hs]
    isplitl []
    · ipureintro; exact isPanic_intoVal _
    imodintro
    iapply HΦ
    iframe Hs2 Hnew_cap H
    unfold sliceKeep
    iright
    isplitr
    · ipureintro
      constructor <;> word
    iexists vs
    iframe Hs Hcap

end wps

end EtcdGrove
end Perennial

/-
`internal/strconv`'s `AppendUint` and `AppendInt` in base 10, which `strconv`'s call.
-/
module

public import Spec.strconv.AppendUint
public import Perennial.Proof.internal.strconv.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.strconv.Assumptions]

/-- `internal/strconv`'s `AppendUint` in base 10. -/
theorem strconv.internalAppendUint :
    ∀ (dst : GoSlice) (bs : List w8) (i : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.strconv ∗ dst ↦* bs ∗ ownSliceCap w8 dst (DFrac.own 1) }}
      (App (App (App (Val (@! _root_.Perennial.internal.strconv.AppendUint)) (Val #dst)) (Val #i)) (Val #(W64 10)))
    {{ (dst' : GoSlice), RET #dst';
        dst' ↦* (bs ++ _root_.Perennial.internal.strconv.fmtUint i (W64 10)) ∗
          ownSliceCap w8 dst' (DFrac.own 1) }} := by
  intro dst bs i
  wp_start as ⟨Hd, Hcap⟩
  wp_auto
  wp_if_destruct
  · wp_apply _root_.Perennial.internal.strconv.wp_small i (by word) (by word)
    wp_apply wp_string_to_bytes as %sl ⟨Hsl, -⟩
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hd $Hcap $Hsl] as %d' ⟨Hd', Hcap', -⟩
    iapply HΦ
    iframe
  · ihave Hsl := slice_array (GF := GF) a_ptr _ _ (by decide) $$ a
    simp only [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0,
      show W64 24 - W64 0 = W64 24 from rfl]
    have hz : (zero_val (GoArray w8 24)).arr.length = 24 := rfl
    wp_apply _root_.Perennial.internal.strconv.wp_formatBase10 _ _ i (by omega) $$ Hsl as %j ⟨%Hj, Hsl⟩
    rw [hz] at Hj
    have hl := _root_.Perennial.internal.strconv.fmtUint10_length_le i
    have hj0 : 0 ≤ sint.Z j := by omega
    have hj24 : sint.Z j ≤ 24 := by omega
    have hjn : (sint.nat j : Int) = sint.Z j := by word
    have htake : (List.take (sint.nat j) (List.replicate 24 (zero_val w8))).length = sint.nat j := by
      simp; omega
    ihave Hsl := (ownSlice_trivial_slice (V := w8) _ _ _).1 $$ Hsl
    ihave ⟨Hpre, Hsuf⟩ := (ownSlice_split (V := w8) j _ _ _ (W64 0) _ ⟨by word, by word, by word⟩).1 $$ Hsl
    rw [show sint.nat (W64 0) = 0 from rfl, Nat.sub_zero, List.drop_left' htake]
    rw [ite_eq_left ⟨hj0, by word, by word⟩,
      show slice.mk (arrayIndexRef w8 (sint.Z j) a_ptr) (W64 24 - j) (W64 24 - j) =
        slice.slice (slice.mk a_ptr (W64 24) (W64 24)) w8 j (slice.mk a_ptr (W64 24) (W64 24)).len
        from rfl]
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hd $Hcap $Hsuf] as %d' ⟨Hd', Hcap', -⟩
    iapply HΦ
    iframe

/-- `internal/strconv`'s `AppendInt` in base 10. -/
theorem strconv.internalAppendInt :
    ∀ (dst : GoSlice) (bs : List w8) (i : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.strconv ∗ dst ↦* bs ∗ ownSliceCap w8 dst (DFrac.own 1) }}
      (App (App (App (Val (@! _root_.Perennial.internal.strconv.AppendInt)) (Val #dst)) (Val #i)) (Val #(W64 10)))
    {{ (dst' : GoSlice), RET #dst';
        dst' ↦* (bs ++ _root_.Perennial.internal.strconv.fmtInt i (W64 10)) ∗
          ownSliceCap w8 dst' (DFrac.own 1) }} := by
  intro dst bs i
  wp_start as ⟨Hd, Hcap⟩
  wp_auto
  have h0 : sint.Z (W64 0) = 0 := rfl
  wp_if_destruct
  · wp_apply (wp_slice_literal (l := [W8 45])); isplitr; (· ipureintro; rfl); iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply wp_slice_append (V := w8) _ _ _ _ _ $$ [$Hd $Hcap $Hsl] as %d1 ⟨Hd, Hcap, -⟩
    wp_apply strconv.internalAppendUint _ _ _ $$ [$Hd $Hcap] as %d' ⟨Hd, Hcap⟩
    unfold _root_.Perennial.internal.strconv.fmtInt
    rw [ite_eq_left (by omega)]
    iapply HΦ
    rw [List.append_assoc]
    iframe
  · wp_apply strconv.internalAppendUint _ _ _ $$ [$Hd $Hcap] as %d' ⟨Hd, Hcap⟩
    unfold _root_.Perennial.internal.strconv.fmtInt
    rw [ite_eq_right (by omega)]
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial

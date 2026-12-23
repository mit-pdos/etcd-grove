/-
The proof of `strconv.AppendInt` in base 10.
-/
module

public import Spec.strconv.AppendInt
public import Proof.strconv.AppendUint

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

theorem strconv.AppendInt.wp_proof : strconv.AppendInt.spec (GF := GF) (hG := hG) := by
  intro dst bs i
  wp_start as ⟨Hd, Hcap⟩
  wp_auto
  wp_apply strconv.internalAppendInt _ _ _ $$ [$Hd $Hcap] as %d' ⟨Hd, Hcap⟩
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial

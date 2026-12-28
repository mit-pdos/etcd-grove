/- The proof of `Spec/net/netip/appendDecimal.lean`. -/
module
public import Spec.net.netip.appendDecimal

@[expose] public section
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace net.netip
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem' : net.netip.Assumptions]

theorem appendDecimal.wp_proof : appendDecimal.spec (GF := GF) (hG := hG) := by
  intro sl bs x
  wp_start as ⟨Hs, Hcap⟩
  have hx := x.isLt
  have hx3 : x.toNat / 100 < 10 := by omega
  have e100 : (x / W8 100).toNat = x.toNat / 100 := by rw [BitVec.toNat_udiv]; rfl
  have e10 : (x / W8 10 % W8 10).toNat = x.toNat / 10 % 10 := by rw [BitVec.toNat_umod, BitVec.toNat_udiv]; rfl
  have e1 : (x % W8 10).toNat = x.toNat % 10 := by rw [BitVec.toNat_umod]; rfl
  have z100 : uint.Z (W8 100) = 100 := by decide
  have z10 : uint.Z (W8 10) = 10 := by decide
  have zx : uint.Z x = (x.toNat : Int) := rfl
  wp_auto
  wp_if_destruct
  · rw [digits_get _ _ e100 hx3]
    wp_auto
    wp_apply wp_slice_literal (V := w8) (t := go.byte) [W8 (48 + (x.toNat / 100 : Nat))]
    isplitr
    · ipureintro; rfl
    iintro %c1 ⟨Hc1, -⟩
    wp_auto
    wp_apply wp_slice_append (V := w8) sl bs _ _ (DFrac.own 1) $$ [Hs Hcap Hc1] as %s1 ⟨Hs, Hcap, -⟩
    · iframe
    try wp_auto
    rw [decide_eq_true (show uint.Z (W8 10) ≤ uint.Z x by omega)]
    wp_auto
    rw [digits_get _ _ e10 (Nat.mod_lt _ (by decide))]
    wp_auto
    wp_apply wp_slice_literal (V := w8) (t := go.byte) [W8 (48 + (x.toNat / 10 % 10 : Nat))]
    isplitr
    · ipureintro; rfl
    iintro %c2 ⟨Hc2, -⟩
    wp_auto
    wp_apply wp_slice_append (V := w8) s1 _ _ _ (DFrac.own 1) $$ [Hs Hcap Hc2] as %s2 ⟨Hs, Hcap, -⟩
    · iframe
    try wp_auto
    rw [digits_get _ _ e1 (Nat.mod_lt _ (by decide))]
    wp_auto
    wp_apply wp_slice_literal (V := w8) (t := go.byte) [W8 (48 + (x.toNat % 10 : Nat))]
    isplitr
    · ipureintro; rfl
    iintro %c3 ⟨Hc3, -⟩
    wp_auto
    wp_apply wp_slice_append (V := w8) s2 _ _ _ (DFrac.own 1) $$ [Hs Hcap Hc3] as %s3 ⟨Hs, Hcap, -⟩
    · iframe
    try wp_auto
    iapply HΦ
    iframe Hcap
    unfold dec decN
    rw [ite_eq_left (show 100 ≤ x.toNat by omega), ite_eq_left (show 10 ≤ x.toNat by omega)]
    simp only [List.append_assoc]
    iexact Hs
  wp_if_destruct
  · rw [digits_get _ _ e10 (Nat.mod_lt _ (by decide))]
    wp_auto
    wp_apply wp_slice_literal (V := w8) (t := go.byte) [W8 (48 + (x.toNat / 10 % 10 : Nat))]
    isplitr
    · ipureintro; rfl
    iintro %c2 ⟨Hc2, -⟩
    wp_auto
    wp_apply wp_slice_append (V := w8) sl _ _ _ (DFrac.own 1) $$ [Hs Hcap Hc2] as %s2 ⟨Hs, Hcap, -⟩
    · iframe
    try wp_auto
    rw [digits_get _ _ e1 (Nat.mod_lt _ (by decide))]
    wp_auto
    wp_apply wp_slice_literal (V := w8) (t := go.byte) [W8 (48 + (x.toNat % 10 : Nat))]
    isplitr
    · ipureintro; rfl
    iintro %c3 ⟨Hc3, -⟩
    wp_auto
    wp_apply wp_slice_append (V := w8) s2 _ _ _ (DFrac.own 1) $$ [Hs Hcap Hc3] as %s3 ⟨Hs, Hcap, -⟩
    · iframe
    try wp_auto
    iapply HΦ
    iframe Hcap
    unfold dec decN
    rw [ite_eq_right (show ¬ 100 ≤ x.toNat by omega), ite_eq_left (show 10 ≤ x.toNat by omega)]
    simp only [List.append_assoc, List.nil_append]
    iexact Hs
  · rw [digits_get _ _ e1 (Nat.mod_lt _ (by decide))]
    wp_auto
    wp_apply wp_slice_literal (V := w8) (t := go.byte) [W8 (48 + (x.toNat % 10 : Nat))]
    isplitr
    · ipureintro; rfl
    iintro %c3 ⟨Hc3, -⟩
    wp_auto
    wp_apply wp_slice_append (V := w8) sl _ _ _ (DFrac.own 1) $$ [Hs Hcap Hc3] as %s3 ⟨Hs, Hcap, -⟩
    · iframe
    try wp_auto
    iapply HΦ
    iframe Hcap
    unfold dec decN
    rw [ite_eq_right (show ¬ 100 ≤ x.toNat by omega), ite_eq_right (show ¬ 10 ≤ x.toNat by omega)]
    simp only [List.nil_append]
    iexact Hs

end net.netip
end Perennial

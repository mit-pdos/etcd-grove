/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/walMetaAppendVarint.lean`: the loop invariant
holds the bytes appended so far, `pre`, with `pre ++ varintEnc x = varintEnc v`; each round appends
`varintEnc x`'s head (`appendVarint_step`), the last byte is `varintEnc x` itself (`x < 128`). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.walMetaAppendVarint

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- `byte(x & 0x7f) | 0x80`, for `x ≥ 0x80`, then `x >> 7`: `varintEnc x`'s head and the value of its tail. -/
theorem walMeta_appendVarint_step (x : w64) (h : ¬ uint.nat x < 128) :
    varintEnc (uint.nat x) =
      (W8 (uint.Z (x &&& W64 127)) ||| W8 128) :: varintEnc (uint.nat (x >>> W64 7)) := by
  rw [Wire.varintEnc_ge128 h]
  congr 1
  · apply BitVec.eq_of_toNat_eq
    have hm : x.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
    have hand : x.toNat &&& 127 = x.toNat % 128 := Nat.and_two_pow_sub_one_eq_mod x.toNat 7
    have hor : (x.toNat % 128 ||| 128) = x.toNat % 128 + 128 := by
      have := Nat.two_pow_add_eq_or_of_lt (i := 7) hm 1
      simp only [Nat.reducePow, Nat.mul_one] at this
      rw [Nat.or_comm]; omega
    have hA : (x &&& W64 127).toNat = x.toNat % 128 := by
      rw [BitVec.toNat_and, show (W64 127).toNat = 127 from rfl, hand]
    have hL : (W8 (uint.Z (x &&& W64 127))).toNat = x.toNat % 128 := by
      simp only [W8, uint.Z, BitVec.toNat_ofInt, hA]
      omega
    have hR : (W8 ((uint.nat x % 128 + 128 : Nat) : Int)).toNat = x.toNat % 128 + 128 := by
      simp only [W8, uint.nat, BitVec.toNat_ofInt]
      omega
    rw [hR, BitVec.toNat_or, hL, show (W8 128).toNat = 128 from rfl, hor]
  · congr 1
    simp [uint.nat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem walMetaAppendVarint.wp_proof : walMetaAppendVarint.spec (GF := GF) (hG := hG) := by
  intro b vs v
  wp_start as ⟨Hb, Hcap⟩
  wp_auto
  ihave HI : (∃ (x : w64) (s : GoSlice) (pre : List w8), "x" ∷ x_ptr ↦ x ∗ "b" ∷ b_ptr ↦ s ∗
      "Hb" ∷ s ↦* (vs ++ pre) ∗ "Hcap" ∷ ownSliceCap w8 s (DFrac.own 1) ∗
      "%Hpre" ∷ ⌜pre ++ varintEnc (uint.nat x) = varintEnc (uint.nat v)⌝ : IProp GF)
      $$ [x b Hb Hcap]
  · iexists v, b, []
    simp only [List.append_nil, List.nil_append]
    iframe
  wp_for HI
  wp_if_destruct
  · have hx : ¬ uint.nat x < 128 := by word
    wp_apply wp_slice_literal (V := w8) [_]
    isplitr
    · ipureintro; rfl
    iintro %lit ⟨Hlit, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hlit] as %s' ⟨Hb, Hcap, -⟩
    try wp_auto
    wp_for_post
    iframe
    iexists _, s', pre ++ [W8 (uint.Z (x &&& W64 127)) ||| W8 128]
    simp only [List.append_assoc, List.singleton_append]
    iframe
    ipureintro
    rw [← Hpre, walMeta_appendVarint_step x hx]
  · have hx : uint.nat x < 128 := by word
    wp_apply wp_slice_literal (V := w8) [_]
    isplitr
    · ipureintro; rfl
    iintro %lit ⟨Hlit, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Hb $Hcap $Hlit] as %s' ⟨Hb, Hcap, -⟩
    try wp_auto
    iapply HΦ
    rw [← Hpre, Wire.varintEnc_lt128 hx]
    have hb : W8 (uint.Z x) = W8 (uint.nat x : Int) := by simp [uint.Z, uint.nat]
    rw [← hb]
    simp only [List.append_assoc]
    iframe

end proof

end EtcdGrove
end Perennial

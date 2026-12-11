/-
Proof of `Spec/math/bits/LeadingZeros64.lean`: `64 - Len64(x)`, over Perennial's `Len64` spec. Lean-first.
-/
module

public import Spec.math.bits.LeadingZeros64
public import Perennial.Spec.math.bits.Len64

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-- The arithmetic, over `Nat`. -/
theorem math.bits.leadingZeros64_nat (a L : Nat) (hl : L ≤ 64) (hlt : a < 2 ^ L)
    (hge : a = 0 ∨ 2 ^ L ≤ 2 * a) :
    a * 2 ^ (64 - L) < 2 ^ 64 ∧ (a ≠ 0 → 2 ^ 63 ≤ a * 2 ^ (64 - L)) := by
  have hsplit : 2 ^ 64 = 2 ^ L * 2 ^ (64 - L) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hl]
  have hpos : 0 < 2 ^ (64 - L) := Nat.two_pow_pos _
  refine ⟨?_, ?_⟩
  · rw [hsplit]
    exact Nat.mul_lt_mul_of_pos_right hlt hpos
  · intro hx
    rcases hge with h | h
    · exact absurd h hx
    have h64 : 2 ^ 64 ≤ 2 * a * 2 ^ (64 - L) := by
      rw [hsplit]; exact Nat.mul_le_mul_right _ h
    rw [Nat.mul_assoc] at h64
    generalize a * 2 ^ (64 - L) = P at *
    omega

/-- The arithmetic: `64 - l` leading zeros of an `x` of bit length `l`. -/
theorem math.bits.leadingZeros64_arith (x l : w64) (hl : uint.Z l ≤ 64)
    (hlt : uint.Z x < 2 ^ uint.nat l) (hge : x = 0 ∨ 2 ^ uint.nat l ≤ 2 * uint.Z x) :
    uint.Z (W64 64 - l) ≤ 64 ∧ uint.Z x * 2 ^ uint.nat (W64 64 - l) < 2 ^ 64 ∧
      (x ≠ 0 → 2 ^ 63 ≤ uint.Z x * 2 ^ uint.nat (W64 64 - l)) := by
  have hn : uint.nat (W64 64 - l) = 64 - uint.nat l := by word
  have hl' : uint.nat l ≤ 64 := by word
  have hx : uint.Z x = (uint.nat x : Int) := by word
  have hlt' : uint.nat x < 2 ^ uint.nat l := by rw [hx] at hlt; exact_mod_cast hlt
  have hge' : uint.nat x = 0 ∨ 2 ^ uint.nat l ≤ 2 * uint.nat x := by
    rcases hge with h | h
    · left; subst h; rfl
    · right; rw [hx] at h; exact_mod_cast h
  obtain ⟨h1, h2⟩ := math.bits.leadingZeros64_nat (uint.nat x) (uint.nat l) hl' hlt' hge'
  refine ⟨by word, ?_, ?_⟩
  · rw [hn, hx]; exact_mod_cast h1
  · intro hne
    have : uint.nat x ≠ 0 := by
      intro h0; apply hne; word
    rw [hn, hx]; exact_mod_cast h2 this

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.bits.Assumptions]

theorem math.bits.LeadingZeros64.wp_proof
    (hLen64 : _root_.Perennial.math.bits.Len64.spec (GF := GF) (hG := hG)) :
    math.bits.LeadingZeros64.spec (GF := GF) (hG := hG) := by
  intro x
  wp_start
  wp_auto
  wp_apply hLen64 x as %l %hl
  wp_end
  ipureintro
  exact math.bits.leadingZeros64_arith x l hl.1 hl.2.1 hl.2.2.1

end proof

end EtcdGrove
end Perennial

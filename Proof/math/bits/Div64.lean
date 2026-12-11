/-
Proof of `Spec/math/bits/Div64.lean` over Perennial's translation of `Div64` (go1.27.3 `math/bits/bits.go`:
Hacker's Delight's `divlu`, Knuth's algorithm D in base `2^32`). Lean-first.

The proof: with `s = LeadingZeros64(y)`, `Y = y << s` has its top bit set and `U = (hi·2^64 + lo)·2^s` is
`un32·2^64 + un1·2^32 + un0`. Each of the two digit steps computes the digit `q = (u·2^32 + d) / Y` of a
`u < Y` (`div64_est`, `div64_dec`, `div64_exit`, `div64_break`): the estimate `u / yn1` is at least `q` and at
most `2^32 + 1`, and the correction loop keeps `q ≤ q̂`, `r̂ + q̂·yn1 = u` and `r̂ < 2^32` until it stops at
`q̂ = q` (no correction needed, or `r̂ ≥ 2^32`). Then `U = (q1·2^32 + q0)·Y + r0` with `r0 < Y`, and `r0 >> s`
is the remainder (`div64_final`).
-/
module

public import Spec.math.bits.Div64
public import Spec.math.bits.LeadingZeros64

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-! ### The arithmetic of a digit step (over `Nat`) -/

theorem math.bits.div64_Ysplit (Y : Nat) :
    Y = Y / 2 ^ 32 * 2 ^ 32 + Y % 2 ^ 32 ∧ Y % 2 ^ 32 < 2 ^ 32 :=
  ⟨(Nat.div_add_mod' Y (2 ^ 32)).symm, Nat.mod_lt _ (Nat.two_pow_pos 32)⟩

/-- `q·Y` split along `Y`'s two digits. -/
theorem math.bits.div64_qY (Y q : Nat) :
    q * Y = q * (Y / 2 ^ 32) * 2 ^ 32 + q * (Y % 2 ^ 32) := by
  conv => lhs; rw [(math.bits.div64_Ysplit Y).1]
  simp only [Nat.mul_add, Nat.mul_assoc]

/-- The estimate `u / yn1` is at least the digit `(u·2^32+d)/Y` and at most `2^32 + 1`; the digit is below
`2^32`. -/
theorem math.bits.div64_est (Y u d : Nat) (hY1 : 2 ^ 63 ≤ Y) (hu : u < Y) (hd : d < 2 ^ 32) :
    (u * 2 ^ 32 + d) / Y ≤ u / (Y / 2 ^ 32) ∧ u / (Y / 2 ^ 32) ≤ 2 ^ 32 + 1 ∧
      (u * 2 ^ 32 + d) / Y < 2 ^ 32 := by
  obtain ⟨hYs, h0⟩ := math.bits.div64_Ysplit Y
  have h1 : 2 ^ 31 ≤ Y / 2 ^ 32 := by omega
  have hYpos : 0 < Y := by omega
  have hQY : (u * 2 ^ 32 + d) / Y * Y ≤ u * 2 ^ 32 + d := Nat.div_mul_le_self _ _
  have hexp := math.bits.div64_qY Y ((u * 2 ^ 32 + d) / Y)
  have hq := Nat.div_mul_le_self u (Y / 2 ^ 32)
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.le_div_iff_mul_le (by omega)]
    generalize (u * 2 ^ 32 + d) / Y * (Y / 2 ^ 32) = P at *
    generalize (u * 2 ^ 32 + d) / Y * (Y % 2 ^ 32) = R at *
    generalize (u * 2 ^ 32 + d) / Y * Y = QY at *
    omega
  · apply Nat.le_of_not_lt; intro hc
    have : (2 ^ 32 + 2) * (Y / 2 ^ 32) ≤ u / (Y / 2 ^ 32) * (Y / 2 ^ 32) :=
      Nat.mul_le_mul_right _ (by omega)
    generalize u / (Y / 2 ^ 32) * (Y / 2 ^ 32) = A at *
    generalize Y / 2 ^ 32 = yn1 at *
    generalize Y % 2 ^ 32 = yn0 at *
    omega
  · rw [Nat.div_lt_iff_lt_mul hYpos]
    have : (u + 1) * 2 ^ 32 ≤ Y * 2 ^ 32 := Nat.mul_le_mul_right _ hu
    omega

/-- A correction is taken only above the digit. -/
theorem math.bits.div64_dec (Y u d q r : Nat) (hY1 : 2 ^ 63 ≤ Y) (hu : u < Y) (hd : d < 2 ^ 32)
    (hr : r + q * (Y / 2 ^ 32) = u)
    (hc : 2 ^ 32 ≤ q ∨ 2 ^ 32 * r + d < q * (Y % 2 ^ 32)) :
    (u * 2 ^ 32 + d) / Y < q := by
  rcases hc with hc | hc
  · have := (math.bits.div64_est Y u d hY1 hu hd).2.2
    omega
  · rw [Nat.div_lt_iff_lt_mul (by omega)]
    have hexp := math.bits.div64_qY Y q
    generalize q * (Y / 2 ^ 32) = P at *
    generalize q * (Y % 2 ^ 32) = R at *
    generalize q * Y = QY at *
    omega

/-- No correction needed: the estimate is the digit. -/
theorem math.bits.div64_exit (Y u d q r : Nat) (hY1 : 2 ^ 63 ≤ Y)
    (hr : r + q * (Y / 2 ^ 32) = u) (hc : q * (Y % 2 ^ 32) ≤ 2 ^ 32 * r + d)
    (hQ : (u * 2 ^ 32 + d) / Y ≤ q) :
    q = (u * 2 ^ 32 + d) / Y := by
  have : q ≤ (u * 2 ^ 32 + d) / Y := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hexp := math.bits.div64_qY Y q
    generalize q * (Y / 2 ^ 32) = P at *
    generalize q * (Y % 2 ^ 32) = R at *
    generalize q * Y = QY at *
    omega
  omega

/-- The loop's `break` (`r̂ ≥ 2^32`): the estimate is the digit. -/
theorem math.bits.div64_break (Y u d q r : Nat) (hY1 : 2 ^ 63 ≤ Y)
    (hr : r + q * (Y / 2 ^ 32) = u) (h : 2 ^ 32 ≤ r) (hq : q ≤ 2 ^ 32)
    (hQ : (u * 2 ^ 32 + d) / Y ≤ q) :
    q = (u * 2 ^ 32 + d) / Y := by
  have : q ≤ (u * 2 ^ 32 + d) / Y := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hexp := math.bits.div64_qY Y q
    have h0 := (math.bits.div64_Ysplit Y).2
    have hR : q * (Y % 2 ^ 32) ≤ 2 ^ 32 * (Y % 2 ^ 32) := Nat.mul_le_mul_right _ hq
    generalize q * (Y / 2 ^ 32) = P at *
    generalize q * (Y % 2 ^ 32) = R at *
    generalize q * Y = QY at *
    generalize Y % 2 ^ 32 = yn0 at *
    omega
  omega

/-! ### The `uint64` operations of a digit step -/

theorem math.bits.div64_c32 : (W64 4294967296).toNat = 2 ^ 32 := by decide

/-- A digit step's invariant: `r̂ + q̂·yn1 = u`, `r̂ < 2^32`, and `q ≤ q̂ ≤ 2^32 + 1`. -/
def math.bits.div64Inv (Y u d : Nat) (q r : w64) : Prop :=
  r.toNat + q.toNat * (Y / 2 ^ 32) = u ∧ r.toNat < 2 ^ 32 ∧ (u * 2 ^ 32 + d) / Y ≤ q.toNat ∧
    q.toNat ≤ 2 ^ 32 + 1

/-- The estimate and its remainder establish the invariant. -/
theorem math.bits.div64_init (Yw uw yn1w : w64) (d : Nat) (hY1 : 2 ^ 63 ≤ Yw.toNat)
    (hyn1 : yn1w.toNat = Yw.toNat / 2 ^ 32) (hu : uw.toNat < Yw.toNat) (hd : d < 2 ^ 32) :
    math.bits.div64Inv Yw.toNat uw.toNat d (uw / yn1w) (uw - uw / yn1w * yn1w) := by
  obtain ⟨hQ, hq, -⟩ := math.bits.div64_est Yw.toNat uw.toNat d hY1 hu hd
  have hy1 : 0 < yn1w.toNat := by omega
  have hy2 : yn1w.toNat < 2 ^ 32 := by have := Yw.isLt; omega
  have hqn : (uw / yn1w).toNat = uw.toNat / yn1w.toNat := BitVec.toNat_udiv
  have hm := Nat.div_mul_le_self uw.toNat yn1w.toNat
  have hmod := Nat.div_add_mod uw.toNat yn1w.toNat
  have hml := Nat.mod_lt uw.toNat hy1
  have hmul : (uw / yn1w * yn1w).toNat = uw.toNat / yn1w.toNat * yn1w.toNat := by
    rw [BitVec.toNat_mul, hqn]; exact Nat.mod_eq_of_lt (by have := uw.isLt; omega)
  have hsub : (uw - uw / yn1w * yn1w).toNat = uw.toNat - uw.toNat / yn1w.toNat * yn1w.toNat := by
    rw [BitVec.toNat_sub, hmul]; have := uw.isLt; omega
  unfold math.bits.div64Inv
  rw [hsub, hqn, ← hyn1]
  rw [← hyn1] at hQ hq
  rw [Nat.mul_comm yn1w.toNat] at hmod
  refine ⟨by omega, by omega, hQ, hq⟩

/-- The loop condition's second half, at `q̂ < 2^32` and `r̂ < 2^32`: no overflow. -/
theorem math.bits.div64_cond (q r yn0w dw : w64) (hq : q.toNat < 2 ^ 32) (hr : r.toNat < 2 ^ 32)
    (hy0 : yn0w.toNat < 2 ^ 32) (hd : dw.toNat < 2 ^ 32) :
    (uint.Z (W64 4294967296 * r + dw) < uint.Z (q * yn0w)) ↔
      2 ^ 32 * r.toNat + dw.toNat < q.toNat * yn0w.toNat := by
  have h1 : (q * yn0w).toNat = q.toNat * yn0w.toNat := by
    rw [BitVec.toNat_mul]; apply Nat.mod_eq_of_lt
    have : q.toNat * yn0w.toNat ≤ q.toNat * 2 ^ 32 := Nat.mul_le_mul_left _ (Nat.le_of_lt hy0)
    have : q.toNat * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hq (Nat.two_pow_pos _)
    omega
  have h2 : (W64 4294967296 * r + dw).toNat = 2 ^ 32 * r.toNat + dw.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, math.bits.div64_c32]; omega
  show ((W64 4294967296 * r + dw).toNat : Int) < ((q * yn0w).toNat : Int) ↔ _
  rw [h1, h2]; omega

/-- A correction's updates: `q̂ - 1` and `r̂ + yn1`, exact. -/
theorem math.bits.div64_dec_w (q r yn1w : w64) (hq : 1 ≤ q.toNat) (hr : r.toNat < 2 ^ 32)
    (hy1 : yn1w.toNat < 2 ^ 32) :
    (q - W64 1).toNat = q.toNat - 1 ∧ (r + yn1w).toNat = r.toNat + yn1w.toNat := by
  constructor
  · rw [BitVec.toNat_sub]; have := q.isLt; have : (W64 1).toNat = 1 := by decide
    omega
  · rw [BitVec.toNat_add]; omega

theorem math.bits.div64_mod_aux (A d P R : Nat) (hR : R < 2 ^ 64)
    (h : A + d = P + R) :
    (2 ^ 64 - P % 2 ^ 64 + (A % 2 ^ 64 + d) % 2 ^ 64) % 2 ^ 64 = R := by
  omega

/-- The digit step's remainder `u·2^32 + d - q·Y`, exact once `q̂` is the digit. -/
theorem math.bits.div64_rem_w (uw dw Yw q : w64) (hu : uw.toNat < Yw.toNat)
    (hq : q.toNat = (uw.toNat * 2 ^ 32 + dw.toNat) / Yw.toNat) :
    (uw * W64 4294967296 + dw - q * Yw).toNat = (uw.toNat * 2 ^ 32 + dw.toNat) % Yw.toNat := by
  have hYpos : 0 < Yw.toNat := by omega
  have hmod := Nat.div_add_mod (uw.toNat * 2 ^ 32 + dw.toNat) Yw.toNat
  have hml := Nat.mod_lt (uw.toNat * 2 ^ 32 + dw.toNat) hYpos
  have hYlt := Yw.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, math.bits.div64_c32, hq]
  rw [Nat.mul_comm Yw.toNat] at hmod
  exact math.bits.div64_mod_aux _ _ _ _ (by omega) hmod.symm

/-! ### The normalization and the result -/

theorem math.bits.div64_shl (x s : w64) (h : x.toNat * 2 ^ s.toNat < 2 ^ 64) :
    (x <<< s).toNat = x.toNat * 2 ^ s.toNat := by
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem math.bits.div64_shl' (x s : w64) : (x <<< s).toNat = x.toNat * 2 ^ s.toNat % 2 ^ 64 := by
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem math.bits.div64_shr (x s : w64) : (x >>> s).toNat = x.toNat / 2 ^ s.toNat := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem math.bits.div64_mask (x : w64) : (x &&& W64 4294967295).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32

/-- `(hi, lo)` shifted left by `S`, over `Nat`: the high word `hi·2^S + lo / 2^(64-S)` and the low word
`lo·2^S mod 2^64` make `(hi·2^64 + lo)·2^S`. -/
theorem math.bits.div64_U (hi lo S : Nat) (hS : S ≤ 64) :
    (hi * 2 ^ S + lo / 2 ^ (64 - S)) * 2 ^ 64 + lo * 2 ^ S % 2 ^ 64 = (hi * 2 ^ 64 + lo) * 2 ^ S := by
  have hAB : 2 ^ (64 - S) * 2 ^ S = 2 ^ 64 := by rw [← Nat.pow_add, Nat.sub_add_cancel hS]
  have hdiv : lo * 2 ^ S / 2 ^ 64 = lo / 2 ^ (64 - S) := by
    rw [← hAB]; exact Nat.mul_div_mul_right _ _ (Nat.two_pow_pos S)
  have hm := Nat.div_add_mod (lo * 2 ^ S) (2 ^ 64)
  rw [hdiv] at hm
  generalize lo * 2 ^ S % 2 ^ 64 = m at *
  generalize lo / 2 ^ (64 - S) = k at *
  grind

/-- The normalization's facts. -/
theorem math.bits.div64_setup (hi lo y s : w64) (hhy : hi.toNat < y.toNat) (hy0 : 0 < y.toNat)
    (hs1 : y.toNat * 2 ^ s.toNat < 2 ^ 64) :
    s.toNat < 64 ∧ (y <<< s).toNat = y.toNat * 2 ^ s.toNat ∧
    (hi <<< s ||| lo >>> (W64 64 - s)).toNat = hi.toNat * 2 ^ s.toNat + lo.toNat / 2 ^ (64 - s.toNat) ∧
    (hi.toNat * 2 ^ s.toNat + lo.toNat / 2 ^ (64 - s.toNat)) < y.toNat * 2 ^ s.toNat := by
  have hS : s.toNat < 64 := by
    have : 2 ^ s.toNat ≤ y.toNat * 2 ^ s.toNat := Nat.le_mul_of_pos_left _ hy0
    exact (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (Nat.lt_of_le_of_lt this hs1)
  have hAB : 2 ^ (64 - s.toNat) * 2 ^ s.toNat = 2 ^ 64 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hS)]
  have hlo : lo.toNat / 2 ^ (64 - s.toNat) < 2 ^ s.toNat := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, hAB]; exact lo.isLt
  have hhiS : hi.toNat * 2 ^ s.toNat + 2 ^ s.toNat ≤ y.toNat * 2 ^ s.toNat := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hhy
  have hhi : (hi <<< s).toNat = hi.toNat * 2 ^ s.toNat :=
    math.bits.div64_shl hi s (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hhiS) hs1)
  have hsub : (W64 64 - s).toNat = 64 - s.toNat := by
    rw [BitVec.toNat_sub]; have : (W64 64).toNat = 64 := by decide
    omega
  refine ⟨hS, math.bits.div64_shl y s hs1, ?_, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlo _) hhiS⟩
  rw [BitVec.toNat_or, hhi, math.bits.div64_shr, hsub, ← Nat.shiftLeft_eq]
  exact (Nat.shiftLeft_add_eq_or_of_lt hlo _).symm

/-- The result: `U = (q1·2^32 + q0)·Y + r0` with `r0 < Y`, so `q1·2^32 + q0` is `N / y` and `r0 >> S` is
`N mod y`. -/
theorem math.bits.div64_final_aux (u d1 d0 Y q1 r1 q0 r0 M : Nat)
    (hU : u * 2 ^ 64 + d1 * 2 ^ 32 + d0 = M) (h1 : Y * q1 + r1 = u * 2 ^ 32 + d1)
    (h0 : Y * q0 + r0 = r1 * 2 ^ 32 + d0) : M = r0 + Y * (q1 * 2 ^ 32 + q0) := by
  subst hU
  grind

theorem math.bits.div64_final (N y S u d1 d0 Y : Nat) (hy : 0 < y) (hYd : Y = y * 2 ^ S)
    (hU : u * 2 ^ 64 + d1 * 2 ^ 32 + d0 = N * 2 ^ S) :
    (u * 2 ^ 32 + d1) / Y * 2 ^ 32 + ((u * 2 ^ 32 + d1) % Y * 2 ^ 32 + d0) / Y = N / y ∧
      ((u * 2 ^ 32 + d1) % Y * 2 ^ 32 + d0) % Y / 2 ^ S = N % y := by
  have hY : 0 < Y := hYd ▸ Nat.mul_pos hy (Nat.two_pow_pos S)
  have h1 := Nat.div_add_mod (u * 2 ^ 32 + d1) Y
  have h0 := Nat.div_add_mod ((u * 2 ^ 32 + d1) % Y * 2 ^ 32 + d0) Y
  have hr0 := Nat.mod_lt ((u * 2 ^ 32 + d1) % Y * 2 ^ 32 + d0) hY
  have hsum := math.bits.div64_final_aux _ _ _ _ _ _ _ _ _ hU h1 h0
  obtain ⟨hq, hr⟩ := (Nat.div_mod_unique hY).2 ⟨hsum.symm, hr0⟩
  have hq' : N * 2 ^ S / Y = N / y := hYd ▸ Nat.mul_div_mul_right _ _ (Nat.two_pow_pos S)
  have hr' : N * 2 ^ S % Y = N % y * 2 ^ S := hYd ▸ Nat.mul_mod_mul_right _ _ _
  refine ⟨by rw [← hq, hq'], ?_⟩
  rw [← hr, hr']; exact Nat.mul_div_cancel _ (Nat.two_pow_pos S)

/-- A `Nat` below `2^64` as a word. -/
theorem math.bits.div64_W64_nat (n : Nat) (h : n < 2 ^ 64) : (W64 (n : Int)).toNat = n := by
  simp only [W64, BitVec.toNat_ofInt]
  omega

theorem math.bits.div64_divw (a b : w64) :
    W64 ((uint.Z (W64 0) * 2 ^ 64 + uint.Z a) / uint.Z b) = a / b := by
  apply BitVec.eq_of_toNat_eq
  have h : (uint.Z (W64 0) * 2 ^ 64 + uint.Z a) / uint.Z b = ((a.toNat / b.toNat : Nat) : Int) := by
    simp [uint.Z]
  rw [h, BitVec.toNat_udiv,
    math.bits.div64_W64_nat _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)]

theorem math.bits.div64_modw (a b : w64) :
    W64 ((uint.Z (W64 0) * 2 ^ 64 + uint.Z a) % uint.Z b) = a % b := by
  apply BitVec.eq_of_toNat_eq
  have h : (uint.Z (W64 0) * 2 ^ 64 + uint.Z a) % uint.Z b = ((a.toNat % b.toNat : Nat) : Int) := by
    simp [uint.Z]
  rw [h, BitVec.toNat_umod,
    math.bits.div64_W64_nat _ (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt)]

/-- A correction keeps `r̂ + q̂·yn1 = u` and `q ≤ q̂`. -/
theorem math.bits.div64_corr (q r y1 u Q : Nat) (h : r + q * y1 = u) (hq : Q < q) :
    r + y1 + (q - 1) * y1 = u ∧ Q ≤ q - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [Nat.succ_mul] at h
  simp only [Nat.add_sub_cancel]
  omega

/-- The quotient and the remainder as words. -/
theorem math.bits.div64_result (hi lo y q1 q0 u2 d0 Yw s : w64) (hy : 0 < y.toNat)
    (hhy : hi.toNat < y.toNat)
    (hq1 : q1.toNat < 2 ^ 32) (hq0 : q0.toNat < 2 ^ 32)
    (hQ : q1.toNat * 2 ^ 32 + q0.toNat = (hi.toNat * 2 ^ 64 + lo.toNat) / y.toNat)
    (hR : (u2 * W64 4294967296 + d0 - q0 * Yw).toNat / 2 ^ s.toNat =
      (hi.toNat * 2 ^ 64 + lo.toNat) % y.toNat) :
    q1 * W64 4294967296 + q0 = W64 ((uint.Z hi * 2 ^ 64 + uint.Z lo) / uint.Z y) ∧
      (u2 * W64 4294967296 + d0 - q0 * Yw) >>> s =
        W64 ((uint.Z hi * 2 ^ 64 + uint.Z lo) % uint.Z y) := by
  have hN : hi.toNat * 2 ^ 64 + lo.toNat < y.toNat * 2 ^ 64 := by
    have := lo.isLt
    have : (hi.toNat + 1) * 2 ^ 64 ≤ y.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ hhy
    rw [Nat.succ_mul] at this; omega
  have hdl : (hi.toNat * 2 ^ 64 + lo.toNat) / y.toNat < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul hy]; omega
  have hml : (hi.toNat * 2 ^ 64 + lo.toNat) % y.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mod_lt _ hy) y.isLt
  have e1 : (uint.Z hi * 2 ^ 64 + uint.Z lo) / uint.Z y =
      (((hi.toNat * 2 ^ 64 + lo.toNat) / y.toNat : Nat) : Int) := by simp [uint.Z]
  have e2 : (uint.Z hi * 2 ^ 64 + uint.Z lo) % uint.Z y =
      (((hi.toNat * 2 ^ 64 + lo.toNat) % y.toNat : Nat) : Int) := by simp [uint.Z]
  rw [e1, e2]
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [math.bits.div64_W64_nat _ hdl, ← hQ, BitVec.toNat_add, BitVec.toNat_mul, math.bits.div64_c32]
    have : q1.toNat * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hq1 (Nat.two_pow_pos _)
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [math.bits.div64_W64_nat _ hml, ← hR, math.bits.div64_shr]

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.bits.Assumptions]

theorem math.bits.Div64.wp_proof
    (hLZ : math.bits.LeadingZeros64.spec (GF := GF) (hG := hG)) :
    math.bits.Div64.spec (GF := GF) (hG := hG) := by
  intro hi lo y
  wp_start as %hhy
  wp_auto
  wp_if_destruct
  · exfalso; subst_vars; word
  wp_if_destruct
  · exfalso; word
  wp_if_destruct
  · have hy0 : ¬ uint.Z y = 0 := by word
    simp only [hy0, ↓reduceIte]
    (try wp_auto)
    simp only [hy0, ↓reduceIte]
    (try wp_auto)
    rw [math.bits.div64_divw, math.bits.div64_modw]
    iapply HΦ
    itrivial
  wp_apply hLZ y as %s %hs
  (try wp_auto)
  -- the normalization
  have hhy' : hi.toNat < y.toNat := by exact_mod_cast hhy
  have hy0' : 0 < y.toNat := by omega
  have hyne : y ≠ 0 := by intro h; subst h; simp at hy0'
  obtain ⟨-, hs1, hs2⟩ := hs
  have hs1' : y.toNat * 2 ^ s.toNat < 2 ^ 64 := by exact_mod_cast hs1
  have hs2' : 2 ^ 63 ≤ y.toNat * 2 ^ s.toNat := by exact_mod_cast hs2 hyne
  obtain ⟨hS, hYv, hun32v, hun32lt⟩ := math.bits.div64_setup hi lo y s hhy' hy0' hs1'
  have h32 : (W64 32).toNat = 32 := by decide
  have hyn1v : (y <<< s >>> W64 32).toNat = (y <<< s).toNat / 2 ^ 32 := by
    rw [math.bits.div64_shr, h32]
  have hyn0v := math.bits.div64_mask (y <<< s)
  have hun1v : (lo <<< s >>> W64 32).toNat = (lo <<< s).toNat / 2 ^ 32 := by
    rw [math.bits.div64_shr, h32]
  have hun0v := math.bits.div64_mask (lo <<< s)
  have hun10v := math.bits.div64_shl' lo s
  have hY63 : 2 ^ 63 ≤ (y <<< s).toNat := by omega
  have hU := math.bits.div64_U hi.toNat lo.toNat s.toNat (Nat.le_of_lt hS)
  rw [← hun32v, ← hun10v] at hU
  rw [← hYv, ← hun32v] at hun32lt
  have hyn1 : ¬ uint.Z (y <<< s >>> W64 32) = 0 := by
    have : 2 ^ 31 ≤ (y <<< s >>> W64 32).toNat := by omega
    intro h; have h' : (y <<< s >>> W64 32).toNat = 0 := by exact_mod_cast h
    omega
  simp only [hyn1, ↓reduceIte]
  clear hyn1 hun32v hun10v hs1 hs2 hs1' hs2'
  generalize y <<< s >>> W64 32 = yn1w at *
  generalize y <<< s &&& W64 4294967295 = yn0w at *
  generalize hi <<< s ||| lo >>> (W64 64 - s) = uw at *
  generalize lo <<< s >>> W64 32 = d1w at *
  generalize lo <<< s &&& W64 4294967295 = d0w at *
  generalize lo <<< s = un10w at *
  generalize y <<< s = Yw at *
  (try wp_auto)
  have hd1 : d1w.toNat < 2 ^ 32 := by rw [hun1v]; have := un10w.isLt; omega
  have hd0 : d0w.toNat < 2 ^ 32 := by rw [hun0v]; exact Nat.mod_lt _ (Nat.two_pow_pos 32)
  have hyn1lt : yn1w.toNat < 2 ^ 32 := by have := Yw.isLt; omega
  have hyn0lt : yn0w.toNat < 2 ^ 32 := by rw [hyn0v]; exact Nat.mod_lt _ (Nat.two_pow_pos 32)
  have hinit1 := math.bits.div64_init Yw uw yn1w d1w.toNat hY63 hyn1v hun32lt hd1
  wp_join iprop(∃ q r : w64, "q1" ∷ q1_ptr ↦ q ∗ "rhat" ∷ rhat_ptr ↦ r ∗
      "yn1" ∷ yn1_ptr ↦ yn1w ∗ "yn0" ∷ yn0_ptr ↦ yn0w ∗ "un1" ∷ un1_ptr ↦ d1w ∗
      "%Hq" ∷ ⌜q.toNat = (uw.toNat * 2 ^ 32 + d1w.toNat) / Yw.toNat⌝) at next with [q1 rhat yn1 yn0 un1]
    as ⟨%q1v, %r1v, q1, rhat, yn1, yn0, un1, %Hq1⟩
  · ihave HI : (∃ q r : w64, "q1" ∷ q1_ptr ↦ q ∗ "rhat" ∷ rhat_ptr ↦ r ∗
        "%Hinv" ∷ ⌜math.bits.div64Inv Yw.toNat uw.toNat d1w.toNat q r⌝ : IProp GF) $$ [q1 rhat]
    · iexists _, _; iframe; ipureintro; exact hinit1
    wp_for HI
    obtain ⟨hr, hr32, hQ, hqb⟩ := Hinv
    wp_if_destruct
    · have hge : 2 ^ 32 ≤ q.toNat := by show 2 ^ 32 ≤ uint.nat q; word
      have hdec := math.bits.div64_dec Yw.toNat uw.toNat d1w.toNat q.toNat r.toNat hY63 hun32lt hd1
        hr (Or.inl hge)
      obtain ⟨hcr, hcQ⟩ := math.bits.div64_corr q.toNat r.toNat (Yw.toNat / 2 ^ 32) uw.toNat _ hr hdec
      obtain ⟨hqd, hrd⟩ := math.bits.div64_dec_w q r yn1w (Nat.lt_of_le_of_lt (Nat.zero_le _) hdec) hr32 hyn1lt
      (try wp_auto)
      wp_if_destruct
      · have hge' : 2 ^ 32 ≤ (r + yn1w).toNat := by show 2 ^ 32 ≤ uint.nat (r + yn1w); word
        wp_for_post
        wp_join_done
        iexists (q - W64 1), (r + yn1w)
        iframe
        ipureintro
        refine math.bits.div64_break Yw.toNat uw.toNat d1w.toNat _ _ hY63 ?_ hge' ?_ ?_
        · rw [hqd]; rw [hrd, hyn1v] at hge' ⊢; exact hcr
        · omega
        · omega
      · have hlt' : (r + yn1w).toNat < 2 ^ 32 := by show uint.nat (r + yn1w) < 2 ^ 32; word
        wp_for_post
        iframe
        iexists (q - W64 1), (r + yn1w)
        iframe
        ipureintro
        refine ⟨?_, hlt', ?_, ?_⟩
        · rw [hqd, hrd, hyn1v]; exact hcr
        · omega
        · omega
    · have hlt : q.toNat < 2 ^ 32 := by show uint.nat q < 2 ^ 32; word
      (try wp_auto)
      by_cases hc : 2 ^ 32 * r.toNat + d1w.toNat < q.toNat * yn0w.toNat
      · have hc' := (math.bits.div64_cond q r yn0w d1w hlt hr32 hyn0lt hd1).2 hc
        simp only [hc', _root_.decide_true, ↓reduceIte]
        (try wp_auto)
        have hdec := math.bits.div64_dec Yw.toNat uw.toNat d1w.toNat q.toNat r.toNat hY63 hun32lt hd1
          hr (Or.inr (by rw [← hyn0v]; exact hc))
        obtain ⟨hcr, hcQ⟩ := math.bits.div64_corr q.toNat r.toNat (Yw.toNat / 2 ^ 32) uw.toNat _ hr hdec
        obtain ⟨hqd, hrd⟩ := math.bits.div64_dec_w q r yn1w (Nat.lt_of_le_of_lt (Nat.zero_le _) hdec) hr32 hyn1lt
        (try wp_auto)
        wp_if_destruct
        · have hge' : 2 ^ 32 ≤ (r + yn1w).toNat := by show 2 ^ 32 ≤ uint.nat (r + yn1w); word
          wp_for_post
          wp_join_done
          iexists (q - W64 1), (r + yn1w)
          iframe
          ipureintro
          refine math.bits.div64_break Yw.toNat uw.toNat d1w.toNat _ _ hY63 ?_ hge' ?_ ?_
          · rw [hqd]; rw [hrd, hyn1v] at hge' ⊢; exact hcr
          · omega
          · omega
        · have hlt' : (r + yn1w).toNat < 2 ^ 32 := by show uint.nat (r + yn1w) < 2 ^ 32; word
          wp_for_post
          iframe
          iexists (q - W64 1), (r + yn1w)
          iframe
          ipureintro
          refine ⟨?_, hlt', ?_, ?_⟩
          · rw [hqd, hrd, hyn1v]; exact hcr
          · omega
          · omega
      · have hc' : ¬ uint.Z (W64 4294967296 * r + d1w) < uint.Z (q * yn0w) :=
          fun h => hc ((math.bits.div64_cond q r yn0w d1w hlt hr32 hyn0lt hd1).1 h)
        simp only [hc', _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
        (try wp_auto)
        wp_join_done
        iexists q, r
        iframe
        ipureintro
        exact math.bits.div64_exit Yw.toNat uw.toNat d1w.toNat q.toNat r.toNat hY63 hr
          (by rw [← hyn0v]; omega) hQ
  (try wp_auto)
  -- the first digit's remainder, below `Y`
  have hu2 := math.bits.div64_rem_w uw d1w Yw q1v hun32lt Hq1
  have hYpos : 0 < Yw.toNat := by omega
  have hu2lt : (uw * W64 4294967296 + d1w - q1v * Yw).toNat < Yw.toNat := by
    rw [hu2]; exact Nat.mod_lt _ hYpos
  have hyn1z : ¬ uint.Z yn1w = 0 := by
    intro h; have h' : yn1w.toNat = 0 := by exact_mod_cast h
    omega
  simp only [hyn1z, ↓reduceIte]
  generalize uw * W64 4294967296 + d1w - q1v * Yw = u2w at *
  (try wp_auto)
  have hinit2 := math.bits.div64_init Yw u2w yn1w d0w.toNat hY63 hyn1v hu2lt hd0
  wp_join iprop(∃ q r : w64, "q0" ∷ q0_ptr ↦ q ∗ "rhat" ∷ rhat_ptr ↦ r ∗
      "yn1" ∷ yn1_ptr ↦ yn1w ∗ "yn0" ∷ yn0_ptr ↦ yn0w ∗ "un0" ∷ un0_ptr ↦ d0w ∗
      "%Hq" ∷ ⌜q.toNat = (u2w.toNat * 2 ^ 32 + d0w.toNat) / Yw.toNat⌝) at next with [q0 rhat yn1 yn0 un0]
    as ⟨%q0v, %r0v, q0, rhat, yn1, yn0, un0, %Hq0⟩
  · ihave HI : (∃ q r : w64, "q0" ∷ q0_ptr ↦ q ∗ "rhat" ∷ rhat_ptr ↦ r ∗
        "%Hinv" ∷ ⌜math.bits.div64Inv Yw.toNat u2w.toNat d0w.toNat q r⌝ : IProp GF) $$ [q0 rhat]
    · iexists _, _; iframe; ipureintro; exact hinit2
    wp_for HI
    obtain ⟨hr, hr32, hQ, hqb⟩ := Hinv
    wp_if_destruct
    · have hge : 2 ^ 32 ≤ q.toNat := by show 2 ^ 32 ≤ uint.nat q; word
      have hdec := math.bits.div64_dec Yw.toNat u2w.toNat d0w.toNat q.toNat r.toNat hY63 hu2lt hd0
        hr (Or.inl hge)
      obtain ⟨hcr, hcQ⟩ := math.bits.div64_corr q.toNat r.toNat (Yw.toNat / 2 ^ 32) u2w.toNat _ hr hdec
      obtain ⟨hqd, hrd⟩ := math.bits.div64_dec_w q r yn1w (Nat.lt_of_le_of_lt (Nat.zero_le _) hdec) hr32 hyn1lt
      (try wp_auto)
      wp_if_destruct
      · have hge' : 2 ^ 32 ≤ (r + yn1w).toNat := by show 2 ^ 32 ≤ uint.nat (r + yn1w); word
        wp_for_post
        wp_join_done
        iexists (q - W64 1), (r + yn1w)
        iframe
        ipureintro
        refine math.bits.div64_break Yw.toNat u2w.toNat d0w.toNat _ _ hY63 ?_ hge' ?_ ?_
        · rw [hqd]; rw [hrd, hyn1v] at hge' ⊢; exact hcr
        · omega
        · omega
      · have hlt' : (r + yn1w).toNat < 2 ^ 32 := by show uint.nat (r + yn1w) < 2 ^ 32; word
        wp_for_post
        iframe
        iexists (q - W64 1), (r + yn1w)
        iframe
        ipureintro
        refine ⟨?_, hlt', ?_, ?_⟩
        · rw [hqd, hrd, hyn1v]; exact hcr
        · omega
        · omega
    · have hlt : q.toNat < 2 ^ 32 := by show uint.nat q < 2 ^ 32; word
      (try wp_auto)
      by_cases hc : 2 ^ 32 * r.toNat + d0w.toNat < q.toNat * yn0w.toNat
      · have hc' := (math.bits.div64_cond q r yn0w d0w hlt hr32 hyn0lt hd0).2 hc
        simp only [hc', _root_.decide_true, ↓reduceIte]
        (try wp_auto)
        have hdec := math.bits.div64_dec Yw.toNat u2w.toNat d0w.toNat q.toNat r.toNat hY63 hu2lt hd0
          hr (Or.inr (by rw [← hyn0v]; exact hc))
        obtain ⟨hcr, hcQ⟩ := math.bits.div64_corr q.toNat r.toNat (Yw.toNat / 2 ^ 32) u2w.toNat _ hr hdec
        obtain ⟨hqd, hrd⟩ := math.bits.div64_dec_w q r yn1w (Nat.lt_of_le_of_lt (Nat.zero_le _) hdec) hr32 hyn1lt
        (try wp_auto)
        wp_if_destruct
        · have hge' : 2 ^ 32 ≤ (r + yn1w).toNat := by show 2 ^ 32 ≤ uint.nat (r + yn1w); word
          wp_for_post
          wp_join_done
          iexists (q - W64 1), (r + yn1w)
          iframe
          ipureintro
          refine math.bits.div64_break Yw.toNat u2w.toNat d0w.toNat _ _ hY63 ?_ hge' ?_ ?_
          · rw [hqd]; rw [hrd, hyn1v] at hge' ⊢; exact hcr
          · omega
          · omega
        · have hlt' : (r + yn1w).toNat < 2 ^ 32 := by show uint.nat (r + yn1w) < 2 ^ 32; word
          wp_for_post
          iframe
          iexists (q - W64 1), (r + yn1w)
          iframe
          ipureintro
          refine ⟨?_, hlt', ?_, ?_⟩
          · rw [hqd, hrd, hyn1v]; exact hcr
          · omega
          · omega
      · have hc' : ¬ uint.Z (W64 4294967296 * r + d0w) < uint.Z (q * yn0w) :=
          fun h => hc ((math.bits.div64_cond q r yn0w d0w hlt hr32 hyn0lt hd0).1 h)
        simp only [hc', _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
        (try wp_auto)
        wp_join_done
        iexists q, r
        iframe
        ipureintro
        exact math.bits.div64_exit Yw.toNat u2w.toNat d0w.toNat q.toNat r.toNat hY63 hr
          (by rw [← hyn0v]; omega) hQ
  (try wp_auto)
  -- the result
  have hu2r : u2w.toNat < Yw.toNat := hu2lt
  have hsplit : d1w.toNat * 2 ^ 32 + d0w.toNat = un10w.toNat := by
    rw [hun1v, hun0v]; exact Nat.div_add_mod' _ _
  have hfin := math.bits.div64_final (hi.toNat * 2 ^ 64 + lo.toNat) y.toNat s.toNat uw.toNat d1w.toNat
    d0w.toNat Yw.toNat hy0' hYv (by rw [← hU, ← hsplit, Nat.add_assoc])
  have hq1lt : q1v.toNat < 2 ^ 32 := by
    rw [Hq1]; exact (math.bits.div64_est _ _ _ hY63 hun32lt hd1).2.2
  have hq0lt : q0v.toNat < 2 ^ 32 := by
    rw [Hq0]; exact (math.bits.div64_est _ _ _ hY63 hu2r hd0).2.2
  rw [← hu2] at hfin
  obtain ⟨hres1, hres2⟩ := math.bits.div64_result hi lo y q1v q0v u2w d0w Yw s hy0' hhy' hq1lt
    hq0lt (by rw [Hq1, Hq0]; exact hfin.1)
    (by rw [math.bits.div64_rem_w u2w d0w Yw q0v hu2r Hq0]; exact hfin.2)
  rw [hres1, hres2]
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial

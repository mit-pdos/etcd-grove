/-
The lessor's saturating duration arithmetic (lease-fix10, fork `f3380c9`, pinned in `lease-fix10-11`
`90e3e07`, 2026-12-08; `notes/lease-fix10-int-delay.md`): the integer values of `addDurationSat`,
`ttlDuration` and `promoteDelay` (`server/lease/lease.go`, `lessor.go`), the specs' vocabulary.
With the lemmas their proofs use. Pure. Lean-first (no Rocq counterpart).
-/
module

public import Perennial.Std.Word

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace lease

/-- `math.MaxInt64`. -/
def maxI64 : Int := 9223372036854775807

/-- `math.MinInt64`. -/
def minI64 : Int := -9223372036854775808

/-- `z` clamped to the `int64` range. -/
def clampI64 (z : Int) : Int := max minI64 (min maxI64 z)

/-- `addDurationSat(a, b)`: `math.MaxInt64` if either is `math.MaxInt64` (it absorbs: a saturated
duration), else `a + b` clamped to the `int64` range. -/
def addDurationSatZ (a b : Int) : Int :=
  if a = maxI64 ∨ b = maxI64 then maxI64 else clampI64 (a + b)

/-- `ttlDuration(r)`: `r` seconds in nanoseconds, `r * 10^9`, clamped to the `int64` range. -/
def ttlDurationZ (r : Int) : Int := clampI64 (r * 1000000000)

/-- `promoteDelay(e, t, g)` (for `e ≥ 0`, `1 ≤ t ≤ 9223372036`): `math.MaxInt64` if
`e / t > math.MaxInt64 / 10^9`, else `10^9·e/t − g` truncated toward zero, capped at `math.MaxInt64` (it is
never below the `int64` range for an `int64` `g`). -/
def promoteDelayZ (e t g : Int) : Int :=
  if e / t > maxI64 / 1000000000 then maxI64
  else min maxI64 (Int.tdiv (1000000000 * e - g * t) t)

/-! ## Lemmas for the proofs -/

theorem eq_W64_of_sint {v : w64} {z : Int} (h : sint.Z v = z) : v = W64 z := by
  subst h; exact BitVec.ofInt_toInt.symm

theorem sint_toInt_bounds (x : w64) : -9223372036854775808 ≤ sint.Z x ∧ sint.Z x ≤ 9223372036854775807 := by
  have h1 := BitVec.le_toInt x
  have h2 := BitVec.toInt_lt (x := x)
  simp only [sint.Z]
  constructor <;> omega

/-- `sdiv` by a positive divisor of a non-negative dividend is `Int` division. -/
theorem sint_sdiv_nonneg (x y : w64) (hx : 0 ≤ sint.Z x) (hy : 0 < sint.Z y) :
    sint.Z (BitVec.sdiv x y) = sint.Z x / sint.Z y := by
  have hb := sint_toInt_bounds x
  simp only [sint.Z] at *
  rw [BitVec.toInt_sdiv, Int.tdiv_eq_ediv_of_nonneg hx]
  have h1 := Int.ediv_le_self y.toInt hx
  have h2 := Int.ediv_nonneg hx (Int.le_of_lt hy)
  rw [Int.bmod_eq_of_le] <;> omega

theorem sint_srem_nonneg (x y : w64) (hx : 0 ≤ sint.Z x) :
    sint.Z (BitVec.srem x y) = sint.Z x % sint.Z y := by
  simp only [sint.Z] at *
  rw [BitVec.toInt_srem, Int.tmod_eq_emod_of_nonneg hx]

theorem sint_mul_1e9 (x : w64) (h0 : 0 ≤ sint.Z x) (h1 : sint.Z x ≤ 9223372036) :
    sint.Z (W64 1000000000 * x) = 1000000000 * sint.Z x := by
  simp only [sint.Z, W64] at *
  rw [BitVec.toInt_mul]
  have : (BitVec.ofInt 64 1000000000).toInt = 1000000000 := by decide
  rw [this, Int.bmod_eq_of_le] <;> omega

/-- `promoteDelay`'s exact division, from its pieces: `e = q·t + r₀`, `10⁹·r₀ = l·t + r`. -/
theorem tdiv_pieces (E T G Q R L r : Int) (hT : 1 ≤ T) (hE : Q * T + R = E)
    (hL : L * T + r = 1000000000 * R) (hr0 : 0 ≤ r) (hrT : r < T) :
    Int.tdiv (1000000000 * E - G * T) T =
      if 1000000000 * Q - G + L < 0 ∧ r ≠ 0 then 1000000000 * Q - G + L + 1
      else 1000000000 * Q - G + L := by
  have hN : 1000000000 * E - G * T = T * (1000000000 * Q - G + L) + r := by
    rw [← hE]; grind
  rw [hN]
  generalize 1000000000 * Q - G + L = D
  have hT0 : T ≠ 0 := by omega
  by_cases hD : 0 ≤ D
  · have hTD : 0 ≤ T * D := Int.mul_nonneg (by omega) hD
    rw [if_neg (by omega), Int.tdiv_eq_ediv_of_nonneg (by omega),
      show T * D + r = r + D * T by rw [Int.mul_comm]; omega,
      Int.add_mul_ediv_right _ _ hT0, Int.ediv_eq_zero_of_lt hr0 hrT]
    omega
  · have hTD : T * (-D) ≥ T := by
      have := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ -D by omega) (by omega : (0:Int) ≤ T)
      omega
    have hneg : T * D + r = -(T * (-D) - r) := by rw [Int.mul_neg]; omega
    rw [hneg, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    by_cases hr : r = 0
    · subst hr
      rw [if_neg (by omega), Int.sub_zero, Int.mul_comm, Int.mul_ediv_cancel _ hT0]
      omega
    · rw [if_pos ⟨by omega, hr⟩,
        show T * -D - r = (T - r) + (-D - 1) * T by rw [Int.sub_mul, Int.mul_comm (-D)]; omega,
        Int.add_mul_ediv_right _ _ hT0, Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      omega

/-- `promoteDelayZ` in terms of the code's pieces: `q = e / t`, `m = 10⁹·(e % t)`, `lo = m / t`,
`r = m % t` (the `int64` operations). -/
theorem promoteDelayZ_code (e t g : w64) (he : 0 ≤ sint.Z e) (ht1 : 1 ≤ sint.Z t)
    (htK : sint.Z t ≤ 9223372036) :
    promoteDelayZ (sint.Z e) (sint.Z t) (sint.Z g) =
      if 9223372036 < sint.Z (BitVec.sdiv e t) then maxI64
      else min maxI64
        (if 1000000000 * sint.Z (BitVec.sdiv e t) - sint.Z g +
              sint.Z (BitVec.sdiv (W64 1000000000 * BitVec.srem e t) t) < 0 ∧
            sint.Z (BitVec.srem (W64 1000000000 * BitVec.srem e t) t) ≠ 0
          then 1000000000 * sint.Z (BitVec.sdiv e t) - sint.Z g +
              sint.Z (BitVec.sdiv (W64 1000000000 * BitVec.srem e t) t) + 1
          else 1000000000 * sint.Z (BitVec.sdiv e t) - sint.Z g +
              sint.Z (BitVec.sdiv (W64 1000000000 * BitVec.srem e t) t)) := by
  have hT1 : 0 < sint.Z t := by omega
  have hq := sint_sdiv_nonneg e t he hT1
  have hR := sint_srem_nonneg e t he
  have hR0 : 0 ≤ sint.Z e % sint.Z t := Int.emod_nonneg _ (by omega)
  have hRT : sint.Z e % sint.Z t < sint.Z t := Int.emod_lt_of_pos _ hT1
  have hm := sint_mul_1e9 (BitVec.srem e t) (by omega) (by omega)
  have hm0 : 0 ≤ sint.Z (W64 1000000000 * BitVec.srem e t) := by omega
  have hl := sint_sdiv_nonneg (W64 1000000000 * BitVec.srem e t) t hm0 hT1
  have hr := sint_srem_nonneg (W64 1000000000 * BitVec.srem e t) t hm0
  have hr0 : 0 ≤ sint.Z (W64 1000000000 * BitVec.srem e t) % sint.Z t := Int.emod_nonneg _ (by omega)
  have hrT : sint.Z (W64 1000000000 * BitVec.srem e t) % sint.Z t < sint.Z t :=
    Int.emod_lt_of_pos _ hT1
  unfold promoteDelayZ
  rw [hq, hl, hr]
  have hK : maxI64 / 1000000000 = 9223372036 := by decide
  rw [hK]
  by_cases hs : 9223372036 < sint.Z e / sint.Z t
  · rw [if_pos hs, if_pos hs]
  · rw [if_neg hs, if_neg hs]
    rw [tdiv_pieces (sint.Z e) (sint.Z t) (sint.Z g) (sint.Z e / sint.Z t) (sint.Z e % sint.Z t)
      (sint.Z (W64 1000000000 * BitVec.srem e t) / sint.Z t)
      (sint.Z (W64 1000000000 * BitVec.srem e t) % sint.Z t) (by omega)
      (by rw [Int.mul_comm]; exact Int.mul_ediv_add_emod _ _)
      (by rw [Int.mul_comm, Int.mul_ediv_add_emod, hm, hR]) hr0 hrT]

theorem sint_mul_1e9_r (x : w64) (h0 : -9223372036 ≤ sint.Z x) (h1 : sint.Z x ≤ 9223372036) :
    sint.Z (x * W64 1000000000) = sint.Z x * 1000000000 := by
  simp only [sint.Z, W64] at *
  rw [BitVec.toInt_mul]
  have : (BitVec.ofInt 64 1000000000).toInt = 1000000000 := by decide
  rw [this, Int.bmod_eq_of_le] <;> omega

/-- The bounds of `promoteDelay`'s pieces: `q = e / tv ≥ 0` and `0 ≤ lo = 10⁹·(e % tv) / tv < 10⁹`. -/
theorem pd_bounds (e tv : w64) (he : 0 ≤ sint.Z e) (hT : 0 < sint.Z tv) (hTK : sint.Z tv ≤ 9223372036) :
    0 ≤ sint.Z (BitVec.sdiv e tv) ∧
    0 ≤ sint.Z (BitVec.sdiv (W64 1000000000 * BitVec.srem e tv) tv) ∧
    sint.Z (BitVec.sdiv (W64 1000000000 * BitVec.srem e tv) tv) < 1000000000 := by
  have hR := sint_srem_nonneg e tv he
  have hR0 : 0 ≤ sint.Z e % sint.Z tv := Int.emod_nonneg _ (by omega)
  have hRT : sint.Z e % sint.Z tv < sint.Z tv := Int.emod_lt_of_pos _ hT
  have hm := sint_mul_1e9 (BitVec.srem e tv) (by omega) (by omega)
  have hm0 : 0 ≤ sint.Z (W64 1000000000 * BitVec.srem e tv) := by omega
  rw [sint_sdiv_nonneg e tv he hT, sint_sdiv_nonneg _ tv hm0 hT]
  refine ⟨Int.ediv_nonneg he (by omega), Int.ediv_nonneg hm0 (by omega), ?_⟩
  apply Int.ediv_lt_of_lt_mul hT
  have := Int.mul_lt_mul_of_pos_left hRT (by decide : (0:Int) < 1000000000)
  rw [hm, hR]; omega

/-- `ttlDurationZ` is in the `int64` range. -/
theorem sint_W64_ttlDurationZ (r : Int) : sint.Z (W64 (ttlDurationZ r)) = ttlDurationZ r := by
  simp only [sint.Z, W64, BitVec.toInt_ofInt]
  unfold ttlDurationZ clampI64 maxI64 minI64
  rw [Int.bmod_eq_of_le] <;> omega

end lease
end EtcdGrove
end Perennial

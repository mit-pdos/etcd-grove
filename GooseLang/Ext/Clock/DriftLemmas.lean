/-
Lean-first (no Rocq counterpart).

# Consequences of the drift condition (proved)

`drift_chain` (`notes/lease-timing-s5.md` §2): a client reads `v0` (at log position `i0`) before a
lessor's anchor reading `va` (`ia`), the lessor later reads `vn ≥ va + T` (`in`, same machine and
boot as `ia`), and the client then reads `v2` (`i2`, same machine and boot as `i0`). Then the client's
clock shows at least `T·(1 − ρ)/(1 + ρ)` between its two readings. It names no margin; `margin_ok`
turns it into the client's deadline `v0 + T·(1 − margin)` for a margin of at least `2ρ/(1 + ρ)`, so a
change of ρ re-checks only the constants.
-/
module

public import GooseLang.Ext.Clock.Drift

@[expose] public section

namespace Perennial
namespace Clock

/-- Multiply a non-negative factor into both sides (core's `Int` lemma, named for the uses below). -/
private theorem mul_le_mul_left' {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Int.mul_le_mul_of_nonneg_left h hc

/-- **The chain.** Readings in log order `i0 ≤ ia ≤ in ≤ i2`, `ia`/`in` of one machine and boot,
`i0`/`i2` of one machine and boot, and `vn − va ≥ T`: then
`(1 + ρ)·(v2 − v0) ≥ (1 − ρ)·T`, multiplied out by `10⁶`. -/
theorem drift_chain {rhoPpm : Int} {log : List Reading} (hρ0 : 0 ≤ rhoPpm) (hρ1 : rhoPpm ≤ ppm)
    (hdrift : DriftOk rhoPpm log)
    {i0 ia in_ i2 : Nat} {r0 ra rn r2 : Reading} {T : Int}
    (h0 : log[i0]? = some r0) (ha : log[ia]? = some ra) (hn : log[in_]? = some rn)
    (h2 : log[i2]? = some r2)
    (h0a : i0 ≤ ia) (han : ia ≤ in_) (hn2 : in_ ≤ i2)
    (hlm : ra.machine = rn.machine) (hlb : ra.boot = rn.boot)
    (hcm : r0.machine = r2.machine) (hcb : r0.boot = r2.boot)
    (hT : T ≤ rn.value - ra.value) :
    (ppm - rhoPpm) * T ≤ (ppm + rhoPpm) * (r2.value - r0.value) := by
  obtain ⟨D, τ, hD, hmono, hpair⟩ := hdrift
  have hlen2 : i2 < log.length := by
    rcases Nat.lt_or_ge i2 log.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at h2; cases h2
  have hlenn : in_ < log.length := Nat.lt_of_le_of_lt hn2 hlen2
  -- the lessor's clock runs at most 1 + ρ: (1 + ρ)(τn − τa) ≥ 10⁶·D·T
  have hl := (hpair ia in_ ra rn ha hn han hlm hlb).2
  -- the client's clock runs at least 1 − ρ: 10⁶·D·(v2 − v0) ≥ (1 − ρ)(τ2 − τ0)
  have hc := (hpair i0 i2 r0 r2 h0 h2 (Nat.le_trans h0a (Nat.le_trans han hn2)) hcm hcb).1
  -- real time: τ2 − τ0 ≥ τn − τa
  have hτ0 : τ i0 ≤ τ ia := hmono i0 ia h0a (Nat.lt_of_le_of_lt han hlenn)
  have hτ2 : τ in_ ≤ τ i2 := hmono in_ i2 hn2 hlen2
  have hspan : τ in_ - τ ia ≤ τ i2 - τ i0 := by omega
  have hm : 0 ≤ ppm - rhoPpm := by omega
  have hp : 0 ≤ ppm + rhoPpm := by unfold ppm at *; omega
  have hppm : (0 : Int) < ppm := by unfold ppm; decide
  -- 10⁶·D·T ≤ 10⁶·D·(vn − va) ≤ (1 + ρ)(τn − τa)
  have h1 : ppm * D * T ≤ (ppm + rhoPpm) * (τ in_ - τ ia) :=
    Int.le_trans (mul_le_mul_left' hT (Int.le_of_lt (Int.mul_pos hppm hD))) hl
  -- multiply by (1 − ρ) and chain through the span
  have h2' : (ppm - rhoPpm) * (ppm * D * T) ≤
      (ppm - rhoPpm) * ((ppm + rhoPpm) * (τ i2 - τ i0)) :=
    mul_le_mul_left' (Int.le_trans h1 (mul_le_mul_left' hspan hp)) hm
  have h3 : (ppm + rhoPpm) * ((ppm - rhoPpm) * (τ i2 - τ i0)) ≤
      (ppm + rhoPpm) * (ppm * D * (r2.value - r0.value)) :=
    mul_le_mul_left' hc hp
  -- so (ppm·D)·((1 − ρ)T) ≤ (ppm·D)·((1 + ρ)(v2 − v0)); divide by ppm·D > 0
  have h4 : (ppm * D) * ((ppm - rhoPpm) * T) ≤ (ppm * D) * ((ppm + rhoPpm) * (r2.value - r0.value)) := by
    have e1 : (ppm * D) * ((ppm - rhoPpm) * T) = (ppm - rhoPpm) * (ppm * D * T) := by
      grind
    have e2 : (ppm - rhoPpm) * ((ppm + rhoPpm) * (τ i2 - τ i0)) =
        (ppm + rhoPpm) * ((ppm - rhoPpm) * (τ i2 - τ i0)) := by
      grind
    have e3 : (ppm + rhoPpm) * (ppm * D * (r2.value - r0.value)) =
        (ppm * D) * ((ppm + rhoPpm) * (r2.value - r0.value)) := by
      grind
    rw [e1, ← e3]
    exact Int.le_trans h2' (e2 ▸ h3)
  exact Int.le_of_mul_le_mul_left h4 (Int.mul_pos hppm hD)

/-- **The margin step.** If `margin·(1 + ρ) ≥ 2ρ` (multiplied out: `marginPpm·(10⁶ + ρ) ≥ 2ρ·10⁶`,
the client's `marginPpm`; `⌈2ρ/(1 − ρ)⌉` meets it) and the chain's conclusion holds of a
non-negative `T`, then the client's clock shows at least `T·(1 − margin)`: `v2 ≥ v0 + T·(1 − margin)`,
multiplied out by `10⁶`. -/
theorem margin_ok {rhoPpm marginPpm T d : Int} (hρ0 : 0 ≤ rhoPpm) (hT : 0 ≤ T)
    (hmargin : 2 * rhoPpm * ppm ≤ marginPpm * (ppm + rhoPpm))
    (hchain : (ppm - rhoPpm) * T ≤ (ppm + rhoPpm) * d) :
    (ppm - marginPpm) * T ≤ ppm * d := by
  have hp : (0 : Int) < ppm + rhoPpm := by unfold ppm; omega
  -- (1 + ρ)·((1 − m)T) ≤ (1 − ρ)·10⁶·T... scaled: (ppm + ρ)(ppm − m)T ≤ ppm(ppm − ρ)T ≤ ppm(ppm + ρ)d
  have hk : (ppm + rhoPpm) * (ppm - marginPpm) ≤ ppm * (ppm - rhoPpm) := by
    have e : ppm * (ppm - rhoPpm) - (ppm + rhoPpm) * (ppm - marginPpm) =
        marginPpm * (ppm + rhoPpm) - 2 * rhoPpm * ppm := by grind
    omega
  have h1 : (ppm + rhoPpm) * ((ppm - marginPpm) * T) ≤ (ppm + rhoPpm) * (ppm * d) := by
    calc (ppm + rhoPpm) * ((ppm - marginPpm) * T)
        = ((ppm + rhoPpm) * (ppm - marginPpm)) * T := by rw [Int.mul_assoc]
      _ ≤ (ppm * (ppm - rhoPpm)) * T := Int.mul_le_mul_of_nonneg_right hk hT
      _ = ppm * ((ppm - rhoPpm) * T) := by rw [Int.mul_assoc]
      _ ≤ ppm * ((ppm + rhoPpm) * d) :=
          Int.mul_le_mul_of_nonneg_left hchain (by unfold ppm; decide)
      _ = (ppm + rhoPpm) * (ppm * d) := by grind
  exact Int.le_of_mul_le_mul_left h1 hp

end Clock
end Perennial

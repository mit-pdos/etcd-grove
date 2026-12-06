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

namespace Perennial
namespace Clock

/-- **The chain through a confirmation** (the periodic confirmation of the lease fix
`lease-fix2/2026-12-06`, etcd-grove#90 7462135457). The client reads `v0` (`i0`) before the
renewal's reading `vr` on the confirming primary A (`ir`). A acknowledged the renewal because its
last confirmation reading `vc` (`ic`, same machine and boot as `ir`, `ic ≤ ir`) is at most `δ`
before it. A newer primary B promotes at a reading `vp` (`ip`) after `ic` in the log, and expires the
lease at `vn` (`in`, same machine and boot as `ip`) with `vn − vp ≥ T + D` (`Promote` extends by
`D`). The client then reads `v2` (`i2`, same machine and boot as `i0`). If
`δ·(1 + ρ) ≤ D·(1 − ρ)`, the client's clock shows at least `T·(1 − ρ)/(1 + ρ)`: `drift_chain`'s
conclusion, so `margin_ok` gives the deadline. Margin-free, as `drift_chain`. -/
theorem drift_chain_confirm {rhoPpm : Int} {log : List Reading} (hρ0 : 0 ≤ rhoPpm)
    (hρ1 : rhoPpm ≤ ppm) (hdrift : DriftOk rhoPpm log)
    {i0 ir ic ip in_ i2 : Nat} {r0 rr rc rp rn r2 : Reading} {T D δ : Int}
    (h0 : log[i0]? = some r0) (hr : log[ir]? = some rr) (hc : log[ic]? = some rc)
    (hp : log[ip]? = some rp) (hn : log[in_]? = some rn) (h2 : log[i2]? = some r2)
    (h0r : i0 ≤ ir) (hcr : ic ≤ ir) (hcp : ic ≤ ip) (hpn : ip ≤ in_) (hn2 : in_ ≤ i2)
    (hrn : ir ≤ i2)
    (hAm : rc.machine = rr.machine) (hAb : rc.boot = rr.boot)
    (hBm : rp.machine = rn.machine) (hBb : rp.boot = rn.boot)
    (hCm : r0.machine = r2.machine) (hCb : r0.boot = r2.boot)
    (hδ : rr.value - rc.value ≤ δ) (hexp : T + D ≤ rn.value - rp.value)
    (hδD : (ppm + rhoPpm) * δ ≤ (ppm - rhoPpm) * D) :
    (ppm - rhoPpm) * T ≤ (ppm + rhoPpm) * (r2.value - r0.value) := by
  obtain ⟨E, τ, hE, hmono, hpair⟩ := hdrift
  have hlen2 : i2 < log.length := by
    rcases Nat.lt_or_ge i2 log.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at h2; cases h2
  have hτ0r : τ i0 ≤ τ ir := hmono i0 ir h0r (Nat.lt_of_le_of_lt hrn hlen2)
  have hτcp : τ ic ≤ τ ip :=
    hmono ic ip hcp (Nat.lt_of_le_of_lt (Nat.le_trans hpn hn2) hlen2)
  have hτn2 : τ in_ ≤ τ i2 := hmono in_ i2 hn2 hlen2
  -- B's clock runs at most 1 + ρ; A's and the client's at least 1 − ρ
  have hB := (hpair ip in_ rp rn hp hn hpn hBm hBb).2
  have hA := (hpair ic ir rc rr hc hr hcr hAm hAb).1
  have hC := (hpair i0 i2 r0 r2 h0 h2 (Nat.le_trans h0r hrn) hCm hCb).1
  have hm : 0 ≤ ppm - rhoPpm := by omega
  have hp' : 0 ≤ ppm + rhoPpm := by unfold ppm at *; omega
  have hppm : (0 : Int) < ppm := by unfold ppm; decide
  have hME : 0 < ppm * E := Int.mul_pos hppm hE
  -- the confirmation's real-time span: (1 − ρ)(τr − τc) ≤ ppm·E·δ
  have hA' : (ppm - rhoPpm) * (τ ir - τ ic) ≤ ppm * E * δ :=
    Int.le_trans hA (Int.mul_le_mul_of_nonneg_left hδ (Int.le_of_lt hME))
  -- B's span: ppm·E·(T + D) ≤ (1 + ρ)(τn − τp)
  have hB' : ppm * E * (T + D) ≤ (ppm + rhoPpm) * (τ in_ - τ ip) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left hexp (Int.le_of_lt hME)) hB
  -- the client's real span covers B's minus A's
  have hspan : (τ in_ - τ ip) - (τ ir - τ ic) ≤ τ i2 - τ i0 := by omega
  -- scale: (1+ρ)(1−ρ)(τ2 − τ0) ≥ (1−ρ)·ppm·E·(T + D) − (1+ρ)·ppm·E·δ ≥ (1−ρ)·ppm·E·T
  have k1 : (ppm - rhoPpm) * (ppm * E * (T + D)) ≤
      (ppm - rhoPpm) * ((ppm + rhoPpm) * (τ in_ - τ ip)) :=
    Int.mul_le_mul_of_nonneg_left hB' hm
  have k2 : (ppm + rhoPpm) * ((ppm - rhoPpm) * (τ ir - τ ic)) ≤
      (ppm + rhoPpm) * (ppm * E * δ) :=
    Int.mul_le_mul_of_nonneg_left hA' hp'
  have k3 : (ppm * E) * ((ppm + rhoPpm) * δ) ≤ (ppm * E) * ((ppm - rhoPpm) * D) :=
    Int.mul_le_mul_of_nonneg_left hδD (Int.le_of_lt hME)
  have k4 : ((ppm + rhoPpm) * (ppm - rhoPpm)) * ((τ in_ - τ ip) - (τ ir - τ ic)) ≤
      ((ppm + rhoPpm) * (ppm - rhoPpm)) * (τ i2 - τ i0) :=
    Int.mul_le_mul_of_nonneg_left hspan (Int.mul_nonneg hp' hm)
  have k5 : (ppm + rhoPpm) * ((ppm - rhoPpm) * (τ i2 - τ i0)) ≤
      (ppm + rhoPpm) * (ppm * E * (r2.value - r0.value)) :=
    Int.mul_le_mul_of_nonneg_left hC hp'
  have h6 : (ppm * E) * ((ppm - rhoPpm) * T) ≤
      (ppm * E) * ((ppm + rhoPpm) * (r2.value - r0.value)) := by
    have e1 : (ppm - rhoPpm) * (ppm * E * (T + D)) =
        (ppm * E) * ((ppm - rhoPpm) * T) + (ppm * E) * ((ppm - rhoPpm) * D) := by grind
    have e2 : (ppm - rhoPpm) * ((ppm + rhoPpm) * (τ in_ - τ ip)) -
        (ppm + rhoPpm) * ((ppm - rhoPpm) * (τ ir - τ ic)) =
        ((ppm + rhoPpm) * (ppm - rhoPpm)) * ((τ in_ - τ ip) - (τ ir - τ ic)) := by grind
    have e3 : (ppm + rhoPpm) * (ppm * E * δ) = (ppm * E) * ((ppm + rhoPpm) * δ) := by grind
    have e4 : ((ppm + rhoPpm) * (ppm - rhoPpm)) * (τ i2 - τ i0) =
        (ppm + rhoPpm) * ((ppm - rhoPpm) * (τ i2 - τ i0)) := by grind
    have e5 : (ppm + rhoPpm) * (ppm * E * (r2.value - r0.value)) =
        (ppm * E) * ((ppm + rhoPpm) * (r2.value - r0.value)) := by grind
    omega
  exact Int.le_of_mul_le_mul_left h6 hME

end Clock
end Perennial

namespace Perennial
namespace Clock

/-- **The step form is no stronger than the trace form** (#90 7462479379): a labelling bounds every
pair of readings of one machine and boot iff it bounds every consecutive pair. Bounds on two
adjacent spans add up to the bound on their union, since the condition is linear in the
differences. -/
theorem driftOk_iff_step (rhoPpm : Int) (log : List Reading) :
    DriftOk rhoPpm log ↔ DriftStepOk rhoPpm log := by
  constructor
  · rintro ⟨D, τ, hD, hmono, hpair⟩
    exact ⟨D, τ, hD, hmono, fun i j ri rj hi hj hij hm hb _ =>
      hpair i j ri rj hi hj (Nat.le_of_lt hij) hm hb⟩
  · rintro ⟨D, τ, hD, hmono, hstep⟩
    refine ⟨D, τ, hD, hmono, ?_⟩
    -- strong induction on the span j − i
    suffices H : ∀ n i j (ri rj : Reading), j - i ≤ n → log[i]? = some ri → log[j]? = some rj →
        i ≤ j → ri.machine = rj.machine → ri.boot = rj.boot →
        (ppm - rhoPpm) * (τ j - τ i) ≤ ppm * D * (rj.value - ri.value) ∧
        ppm * D * (rj.value - ri.value) ≤ (ppm + rhoPpm) * (τ j - τ i) by
      intro i j ri rj hi hj hij hm hb
      exact H (j - i) i j ri rj (Nat.le_refl _) hi hj hij hm hb
    intro n
    induction n with
    | zero =>
      intro i j ri rj hn hi hj hij hm hb
      have heq : j = i := by omega
      subst heq
      rw [hi] at hj; cases hj
      simp
    | succ n ihn =>
      have ih : ∀ m, m < n + 1 → ∀ i j (ri rj : Reading), j - i ≤ m → log[i]? = some ri →
          log[j]? = some rj → i ≤ j → ri.machine = rj.machine → ri.boot = rj.boot →
          (ppm - rhoPpm) * (τ j - τ i) ≤ ppm * D * (rj.value - ri.value) ∧
          ppm * D * (rj.value - ri.value) ≤ (ppm + rhoPpm) * (τ j - τ i) :=
        fun m hm i j ri rj hji => ihn i j ri rj (by omega)
      intro i j ri rj hn hi hj hij hm hb
      rcases Nat.eq_or_lt_of_le hij with heq | hlt
      · subst heq
        rw [hi] at hj; cases hj
        simp
      · by_cases hmid : ∃ k rk, i < k ∧ k < j ∧ log[k]? = some rk ∧
            rk.machine = ri.machine ∧ rk.boot = ri.boot
        · obtain ⟨k, rk, hik, hkj, hk, hkm, hkb⟩ := hmid
          have h1 := ih (k - i) (by omega) i k ri rk (Nat.le_refl _) hi hk (Nat.le_of_lt hik)
            hkm.symm hkb.symm
          have h2 := ih (j - k) (by omega) k j rk rj (Nat.le_refl _) hk hj (Nat.le_of_lt hkj)
            (by rw [hkm]; exact hm) (by rw [hkb]; exact hb)
          have e1 : (ppm - rhoPpm) * (τ j - τ i) =
              (ppm - rhoPpm) * (τ k - τ i) + (ppm - rhoPpm) * (τ j - τ k) := by grind
          have e2 : ppm * D * (rj.value - ri.value) =
              ppm * D * (rk.value - ri.value) + ppm * D * (rj.value - rk.value) := by grind
          have e3 : (ppm + rhoPpm) * (τ j - τ i) =
              (ppm + rhoPpm) * (τ k - τ i) + (ppm + rhoPpm) * (τ j - τ k) := by grind
          omega
        · exact hstep i j ri rj hi hj hlt hm hb (fun k rk hik hkj hk ⟨hkm, hkb⟩ =>
            hmid ⟨k, rk, hik, hkj, hk, hkm, hkb⟩)

end Clock
end Perennial

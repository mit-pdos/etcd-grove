/-
**The lessor's handover slack `D` and the primary's acknowledgement window `δ`** (#90, lease timing S5
stage B, 2026-12-06; the fork's `server/config/config.go` at etcd `102a12b5d8`). Lean-first.

- `leaseD x`: `ServerConfig.LeasePromoteExtensionOrDefault()` of a configuration whose
  `LeasePromoteExtension` is `x`: `x` if positive, else `DefaultLeasePromoteExtension`, one second.
- `leaseDelta x`: `ServerConfig.LeaseLocalAckWindow()`: `⌊D·(10^6 − ppm)/(10^6 + ppm)⌋` nanoseconds at
  `ppm = LeaseClockDriftPPM = 100000`, i.e. `⌊D·900000/1100000⌋`; `leaseDelta_bounds`: `0 ≤ δ ≤ D` and
  `δ·(1+ρ) ≤ D·(1−ρ)` at the clock extension's `ρ = 1/10` (`Clock.rho`, `notes/lease-timing-s5.md` §10's
  `δ/(1−ρ) ≤ D/(1+ρ)`).
- `leaseExtOk x`: the configurations whose `δ/2` is positive (`x ≤ 0`, the default, or `x ≥ 3` ns):
  `leasePrimaryLoop`'s `time.NewTicker(δ/2)` panics on a non-positive period
  (`nonissues/etcd-lease-primary-ticker-tiny-extension.md`).
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Golang.Theory
public import GooseLang.Ext.Clock.RealTime

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace config

/-- **`D`**: `LeasePromoteExtensionOrDefault()` at the field's value `x`. -/
def leaseD (x : w64) : w64 := if 0 < sint.Z x then x else W64 1000000000

/-- **`δ`**: `LeaseLocalAckWindow()` at the field's value `x`. -/
def leaseDelta (x : w64) : w64 := W64 (sint.Z (leaseD x) * 900000 / 1100000)

/-- The largest extension `D` (nanoseconds, `7·10^16`, about 810 days) the lessor's `Promote` covers: the lease
package's `promoteDMax` (`lease/LessorTime.lean`, `leaseDMax_eq`), restated here so that the configuration's
condition names it without importing the lease package. -/
def leaseDMax : Int := 70000000000000000

/-- **The configurations `leasePrimaryLoop` and the lessor's `Promote` cover**: `δ/2 > 0` (`x ≤ 0`, the default,
or `x ≥ 3` ns) and, for a set extension, `x ≤ leaseDMax` (2026-12-09, r40, coordinator-E #84 7559695191: an
in-class lease's refresh `Now().Add(D + ttl)` keeps its monotonic reading, `lease.inclass_keeps_mono`). -/
def leaseExtOk (x : w64) : Prop := sint.Z x ≤ 0 ∨ (3 ≤ sint.Z x ∧ sint.Z x ≤ leaseDMax)

/-- The default extension, `time.Second`, as an integer. -/
theorem sint_second : sint.Z (W64 1000000000) = 1000000000 := by
  rfl

theorem leaseD_pos (x : w64) : 0 < sint.Z (leaseD x) := by
  unfold leaseD
  split
  · assumption
  · rw [sint_second]; decide

theorem leaseD_lt (x : w64) : sint.Z (leaseD x) < 2 ^ 63 := by
  word

/-- `δ` as an integer: `⌊D·900000/1100000⌋`. -/
theorem leaseDelta_Z (x : w64) :
    sint.Z (leaseDelta x) = sint.Z (leaseD x) * 900000 / 1100000 := by
  have h1 := leaseD_pos x
  have h2 := leaseD_lt x
  unfold leaseDelta
  have h3 : 0 ≤ sint.Z (leaseD x) * 900000 / 1100000 := by omega
  have h4 : sint.Z (leaseD x) * 900000 / 1100000 < 2 ^ 63 := by omega
  generalize sint.Z (leaseD x) * 900000 / 1100000 = n at h3 h4 ⊢
  word

/-- **`δ`'s bounds** (see the file header). -/
theorem leaseDelta_bounds (x : w64) :
    0 ≤ sint.Z (leaseDelta x) ∧ sint.Z (leaseDelta x) ≤ sint.Z (leaseD x) ∧
      ((sint.Z (leaseDelta x) : Int) : Rat) * (1 + Clock.rho) ≤
        ((sint.Z (leaseD x) : Int) : Rat) * (1 - Clock.rho) := by
  have h1 := leaseD_pos x
  rw [leaseDelta_Z]
  refine ⟨by omega, by omega, ?_⟩
  unfold Clock.rho
  generalize sint.Z (leaseD x) = D at *
  have hi : (D * 900000 / 1100000) * 11 ≤ D * 9 := by omega
  generalize D * 900000 / 1100000 = n at *
  have hc : ((n * 11 : Int) : Rat) ≤ ((D * 9 : Int) : Rat) := by exact_mod_cast hi
  rw [Rat.intCast_mul, Rat.intCast_mul] at hc
  grind

/-- **`δ/2` is positive** at a covered configuration. -/
theorem leaseDelta_half_pos (x : w64) (h : leaseExtOk x) :
    0 < sint.Z (leaseDelta x) / 2 := by
  rw [leaseDelta_Z]
  have h1 := leaseD_pos x
  unfold leaseExtOk at h
  unfold leaseD at h1 ⊢
  have he := sint_second
  split <;> omega

/-- **`D`'s range** at a covered configuration: `0 ≤ D ≤ leaseDMax`. -/
theorem leaseD_range (x : w64) (h : leaseExtOk x) :
    0 ≤ sint.Z (leaseD x) ∧ sint.Z (leaseD x) ≤ leaseDMax := by
  have h1 := leaseD_pos x
  have he := sint_second
  unfold leaseExtOk leaseDMax at h
  unfold leaseD at h1 ⊢
  unfold leaseDMax
  split <;> omega

end config
end EtcdGrove
end Perennial

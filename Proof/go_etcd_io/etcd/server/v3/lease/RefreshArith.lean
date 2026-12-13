/-
The integer facts of a refresh's sum (moved from `Lease__refresh.lean`'s proof, #90 r33, for
`Lease__refreshKeepLater.lean`'s proof too; names and statements unchanged). Pure. Lean-first.
-/
module

public import Perennial.Proof.time.Base
public import Proof.go_etcd_io.etcd.server.v3.lease.SatArith

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open lease

/-- `startNano` (`runtimeNano() − 1` of a reading `mono0`, `nanoOf`) is below a later positive reading. -/
theorem startNano_lt_reading {s mono0 mono : w64} (h : s + 1 = _root_.Perennial.time.nanoOf mono0)
    (hr : sint.Z mono0 ≤ sint.Z mono) (hp : 0 < sint.Z mono) : sint.Z s < sint.Z mono := by
  unfold _root_.Perennial.time.nanoOf at h
  split at h
  · have : s = W64 0 := by word
    subst this; word
  · word

theorem addDurationSatZ_range (a b : Int) : minI64 ≤ addDurationSatZ a b ∧ addDurationSatZ a b ≤ maxI64 := by
  unfold addDurationSatZ clampI64
  split <;> simp only [maxI64, minI64] <;> omega

theorem sint_W64_range {z : Int} (h : minI64 ≤ z ∧ z ≤ maxI64) : sint.Z (W64 z) = z := by
  simp only [sint.Z, W64, BitVec.toInt_ofInt]
  simp only [maxI64, minI64] at h
  rw [Int.bmod_eq_of_le] <;> omega

/-- **A kept monotonic reading is the reading plus the unsaturated sum** (#90 option (b)): `Add` kept it
without wrapping (`monoSpec`), from `Now()`'s `ext = mono − s`, with `0 ≤ s < mono < 2^62`. -/
theorem refresh_nowrap {e' now mono s : w64} {S : Int} (hS : minI64 ≤ S ∧ S ≤ maxI64)
    (h3 : sint.Z e' = sint.Z now + sint.Z (W64 S)) (hnow : now = mono - s)
    (hs0 : 0 ≤ sint.Z s) (hsm : sint.Z s < sint.Z mono) (hm : sint.Z mono < 2 ^ 62) :
    sint.Z e' + sint.Z s = sint.Z mono + S ∧ S < maxI64 := by
  rw [sint_W64_range hS] at h3
  have hsub : sint.Z (mono - s) = sint.Z mono - sint.Z s := by word
  subst hnow
  rw [hsub] at h3
  have hb : sint.Z e' ≤ 9223372036854775807 := by word
  simp only [maxI64] at *
  omega

end EtcdGrove
end Perennial

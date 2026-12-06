/-
**Interim** (etcd-grove#90, S5 stage A): the drift bound between any two readings of one boot
(`Clock.readingDrift.law`), as an axiom. S3 gives it (its `DriftOk`: every pair of one machine's
readings in one boot, at ρ = 10%), transferred onto S2's ghost readings (`machineReadingAt`), with
S2's real times as S3's labelling (`notes/lease-timing-s5.md` §11). S2's spec gives a read only the
step from the previous reading, which the lease cannot chain: its anchor and its expiry check are not
consecutive readings, and it does not see the readings in between. So the lease takes this law.
-/
module

public import GooseLang.Ext.Clock.RealTime

@[expose] public section

noncomputable section

namespace Perennial
namespace Clock

open Iris

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- Interim, replaced by S3's transferred drift bound (`notes/lease-timing-s5.md` §11). -/
axiom interim_readingDrift_law : readingDrift.law (GF := GF) (hG := hG)

end proof

end Clock
end Perennial

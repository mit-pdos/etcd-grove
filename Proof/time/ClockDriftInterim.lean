/-
**Interim, unproved** (etcd-grove#90, S5; `notes/lease-timing-s5.md` §11-§14): the drift bound between
any two readings of one boot (`Clock.readingDrift.law`), over the interim token `Clock.bootReading`. S2
carries no drift bound, by design, and since its minimal state (2026-12-07) no history of a boot's
readings either: a reading's atomic update (`wp_clockNowAU`) gives the boot's previous reading and the
step condition `R prev new` of a restricted semantics (`ClockStepSat R`), but only to the caller of that
read. The lease's anchor and its expiry check are not consecutive readings, and the readings between them
are made by code that does not go through the lease's update (zap, gRPC, raft's ticker, the lessor's own
`scheduleCheckpointIfNeeded`), so a history kept by the lease proof cannot chain the step bounds. The
bound needs a history in S2's state interpretation (`notes/perennial-changes.md`).

What uses it: the lease's `Remaining` (its anchor reading against the expiry check's), and through it
`Lease.expired`. (`time.now.atomic_wp_proof` no longer does: its update passes S2's step facts through.)
-/
module

public import GooseLang.Ext.Clock.RealTime

@[expose] public section

noncomputable section

namespace Perennial
namespace Clock

open Iris

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt clockExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- **Retired as an axiom (2026-12-07): its statement is false** (since S2's minimal state its tokens are
lower bounds, `bootReading (clockMinReading, 0)` always holds; before, a ghost-only entailment over every
`HeapGS`: #90 7468003714, 7468021634; `notes/lease-timing-s5.md` §13, the near-miss). It stays here as a
`sorry` so the proof that takes `readingDrift.law` as a hypothesis (the lease's `Remaining`) still
compiles, is visibly unfinished and cannot land. It goes when the clock's state interpretation keeps the
boot's readings and the read's atomic update gives the bound against them (§14), and `Remaining` takes it
from there. Never make this an axiom. -/
theorem interim_readingDrift_law : readingDrift.law (GF := GF) (hG := hG) := by
  sorry

end proof

end Clock
end Perennial

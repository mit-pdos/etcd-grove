/-
**Interim** (etcd-grove#90, S5 stage A; since the S2 swap of 2026-12-06 the clock's only interim
assumption, `notes/lease-timing-s5.md` §11-§12): the drift bound between any two readings of one boot
(`Clock.readingDrift.law`), as an axiom over S2's ghost readings (`machineReadingAt`, Perennial's
`GooseLang/Ext/Clock/Specs.lean`). S2 carries no drift bound, by design: the drift assumption is
S3's, a step condition on consecutive readings of a boot over the execution's clock log
(`clockLog`). S3's transfer discharges this law: inside S2's state interpretation, which holds each
boot's whole history of readings (`clockLocalCtx`'s list), the step condition over that history gives
every pair by `Clock.driftOk_iff_step` (`GooseLang/Ext/Clock/DriftLemmas.lean`), with S2's real times as
S3's labelling (#90 7465041541).

What uses it: the lease's `Remaining` (its anchor reading against the expiry check's, which are not
consecutive and between which it does not see the other readings), and `time.now.atomic_wp_proof`
(the step from the previous reading that `Clock.readAU` gives a caller: `Clock.driftOk_of_pair`).

As a law over ghost state it is stronger than what S3 will give (a fact of S2's state interpretation,
not of every ghost name a proof could construct a `HeapGS` around); its replacement by S3's transfer
removes that too.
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

/-- Interim, replaced by S3's transferred drift bound (`notes/lease-timing-s5.md` §11-§12). -/
axiom interim_readingDrift_law : readingDrift.law (GF := GF) (hG := hG)

end proof

end Clock
end Perennial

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
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- **Retired as an axiom (2026-12-07): its statement is very likely inconsistent.** A ghost-only
entailment over every `HeapGS` lets a proof build ghost readings around a history of its choosing and
violate the bound (#90 7468003714, 7468021634; `notes/lease-timing-s5.md` §13, the near-miss). It stays
here as a `sorry` so the proofs that take `readingDrift.law` as a hypothesis (the lease's `Remaining`,
`time.now.atomic_wp_proof`) still compile, are visibly unfinished and cannot land. It goes when S2's
clock gives the bound inside the read's atomic update (the Perennial change on `lease-clock`: clock specs
over a restricted semantics, the boot's whole history in the state), and those proofs take it from there.
Never make this an axiom again. -/
theorem interim_readingDrift_law : readingDrift.law (GF := GF) (hG := hG) := by
  sorry

end proof

end Clock
end Perennial

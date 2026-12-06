/-
**Interim** (etcd-grove#90, S5 stage A): `time.Now.atomicSpec` as an axiom. S2 (Perennial branch
`lease-clock/2026-12-06`: `time.Now.spec` over `wp_clockNowAU`) gives all of it but the drift step,
which S3 gives (`notes/lease-timing-s5.md` §10, "The Iris spec of the clock"; §11, stage A). What it
assumes of a run, beyond Perennial's current model of `time.Now` (which returns any `Time`):
* the ghost names are `Clock.interim_realTimeName`, `Clock.interim_machineClockName` and
  `Clock.interim_machineHistName` (`GooseLang/Ext/Clock/RealTime.lean`), which nothing allocates yet:
  S2's state interpretation holds them (its `ClockGlobalGS.timeName`, `ClockGS.name`,
  `ClockGS.histName`);
* the reading is this machine's, in this boot, taken at a real time `τ'` no earlier than any before
  (S2: `ClockGlobal.now`, `ClockReading.real`), recorded as the boot's next reading, at least every
  bound held (S2's `wp_clockNowAU`);
* **S3's part**: the drift step from the boot's previous reading (`Clock.clockDriftStep`, S3's
  `DriftStepOk` at ρ = 10%), the one fact S2's spec does not give.
The result's monotonic reading is `mono − startNano` (`time/time.go`'s `Now`), as S2's.
-/
module

public import Spec.time.NowAtomic

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- Interim, replaced by S2's transferred spec (`notes/lease-timing-s5.md` §10): S2 gives the
reading, S3 the drift step. -/
axiom time.Now.interim_atomic_wp_proof : time.Now.atomicSpec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

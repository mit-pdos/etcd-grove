/-
Lean-first (no Rocq counterpart).

# The clock's environment assumption: bounded drift [Trusted definition!]

`Clock.EnvAssumption` is the environment assumption (`Robustness/Statement.lean`, section "Environment
assumptions") on the clock readings of an execution (etcd-grove#90, S3; `notes/lease-timing-s3-packet.md`),
over S2's clock extension (`clockExt`, Perennial's `GooseLang/Ext/Clock/Impl.lean`): every step of a
reading (`time.now`, the extension's operation `"now"`) satisfies `ReadingOk`, read on the clock's state of
the machine before and after the step and on the reading's result. S2's state (2026-12-07): the real time
`ClockGlobal.now`, a whole number of nanoseconds, model-only (no program observes it); per machine, the
boot's last reading with the real time it was taken at, `ClockLocal.last : Option (w64 × Nat)` (`none`
since the boot started: a crash resets it). A reading returns `(sec, nsec, mono)`, chooses its real time
(at least the current one and the previous reading's) and becomes the boot's `last`. `ReadingOk` is one condition
on the whole reading `(sec, nsec, mono, real)` after the boot's previous reading, `ReadingCond`, the form of S2's
restrictions (`ClockReadingOk`, `clockSemStall`, Perennial `clock-hist/2026-12-07`); its two parts:

* **drift** (`ρ = rho = 1/10`, `GooseLang/Ext/Clock/RealTime.lean`): if the reading is not its boot's first,
  its monotonic value `mono` and real time `τ'` and the boot's previous reading `(v, τ)` satisfy
  `(1 − ρ)(τ' − τ) ≤ mono − v ≤ (1 + ρ)(τ' − τ)` (`driftOk`; signed values, the arithmetic in `ℚ`). The
  real times are the ones S2's semantics records with each reading: whole nanoseconds, so the assumption
  also takes the real time between two readings to be a whole number of nanoseconds (a reading's real
  time is the nanosecond it falls in; nothing here observes finer). This is the step form of the drift
  condition, over consecutive readings of one machine and boot; adding the step bounds up gives the bound
  between any two readings of a boot (`EnvFacts.lean`'s `histOk_pair`).
* **a reading the programs' arithmetic keeps** (Go's `time.Now` stores the monotonic reading in its `Time`
  only when `mono ≠ 0` and the wall clock's seconds are in Go's window, `time.wallMonoWindow`, 1885 to 2157:
  Perennial's `time.Now.spec`; a `Time` without one is compared by the wall clock, which the semantics leaves
  arbitrary):
  - the monotonic value is positive and below `2^60` nanoseconds. It is `CLOCK_MONOTONIC`, the time since
    the machine booted, so this says the machine has run less than about 36 years. The bound keeps the
    lease cache's deadline in `int64`: the deadline is the reading plus at most `ttl · 777777000` ns with
    `ttl ≤ 10⁹` s (about `7.8·10¹⁷`), and `Time.Add` keeps the monotonic reading only if that sum fits;
    and it keeps `Promote`'s piled-up expiries in `int64` (fewer than `2^42` leases at its sort, refreshed
    at 750 a second, on top of a reading and the loop's elapsed time each below `2^60`). Tightened from
    `2^62` (about 146 years) on 2026-12-09 (#90 7543894695).
  - the wall clock's seconds are in Go's window, **at or after 1970** (`wallFloorSec`, 0: the Unix epoch)
    and **before 2125** (`wallLimitSec`, 2125-01-01T00:00:00Z in seconds since the Unix epoch). The cache's deadline `t0.Add(ttl · 777777000 ns)` lies up to about 24.7
    years after the reading, and Go's `Time.Add` keeps the monotonic reading only while the wall seconds it
    packs stay in the window (`addSec`, up to 2157); with the reading before 2125 they do, so the cache's
    `Before` compares monotonic values, never the wall clock.

A thread step that is not a reading, and every crash, satisfy it (`Robustness.ExtStepAssumption`; the crash
part is `True`): it constrains only the values a reading returns (and its model-only real time), never
which program steps are taken. Its sanity facts (`EnvFacts.lean`): a perfect clock satisfies it, and from
every state a reading it allows exists, as long as the boot's monotonic clock stays below `2^60` ns and the
wall clock before 2125.

What it excludes, and its evidence (measured on configuration C, cited, or assumed): `examples/clockdrift/doc.go`
and `results.md` (ρ = 10% is chronyd's own range, `ADJ_TICK` ±10%; #90 7461295694).
-/
module

public import Robustness.Statement
public import GooseLang.Ext.Clock.RealTime

@[expose] public section

noncomputable section

namespace Perennial
namespace Clock

open Robustness

section env
variable [GooseExts] [GooseSemantics] [GoGlobalContext]

/-- 2125-01-01T00:00:00Z in seconds since the Unix epoch (155 years of 365 days and 38 leap days): every
reading's wall clock is earlier (`ReadingOk`), so that the lease cache's deadline, up to about 24.7 years
later, keeps its monotonic reading. -/
def wallLimitSec : Int := 4891363200

/-- 1970-01-01T00:00:00Z in seconds since the Unix epoch: every reading's wall clock is at or after it
(`ReadingOk`), so that an expiry the lessor's `Promote` moves back by less than `2^60` ns (about 36.5 years)
stays in Go's window (`time.wallMonoWindow`, from 1885) when it loses its monotonic reading. -/
def wallFloorSec : Int := 0

/-- **S3's condition on a reading** `(sec, nsec, mono, real)` (the wall clock, the monotonic value, its real
time in whole nanoseconds), after the boot's previous reading `prev` (monotonic value and real time; `none` for
the boot's first): `(mono, real)` is within the drift bound of `prev` (`driftOk`, ρ = 10%); `mono` is in
`(0, 2^60)` nanoseconds (the machine's uptime, `CLOCK_MONOTONIC`: under 36 years); and the wall clock's seconds
`sec` are in Go's window (`time.wallMonoWindow`), at or after 1970 (`wallFloorSec`) and before 2125
(`wallLimitSec`), so that `time.Now` keeps the monotonic reading, and so does `Time.Add` of the lease cache's
deadline. In the form of S2's restrictions (`ClockStepSat`, `clockSemStall`). -/
def ReadingCond (prev : Option (w64 × Nat)) : ClockRead → Prop
  | (sec, _nsec, mono, real) =>
    (∀ p, prev = some p → driftOk p (mono, real)) ∧
    0 < sint.Z mono ∧ sint.Z mono < 2 ^ 60 ∧ time.wallMonoWindow sec ∧
    wallFloorSec ≤ sint.Z sec ∧ sint.Z sec < wallLimitSec

/-- **A reading step is allowed**: from the machine's clock state `s` to `s'`, with the result `e'`: the reading
`(sec, nsec, mono)` that `e'` returns, at the real time `real` that `s'` records with it (`s'.last`), satisfies
`ReadingCond` after the boot's previous reading `s.last`. (S2's `ClockReadingOk ReadingCond s e' s'`, spelled
out: `EnvFacts.lean`'s `readingOk_iff`.) -/
def ReadingOk (s s' : ClockLocal) (e' : Expr) : Prop :=
  ∀ (sec : w64) (nsec : w32) (mono : w64) (real : Nat), e' = Val (PairV (PairV #sec #nsec) #mono) →
    s'.last = some (mono, real) → ReadingCond s.last (sec, nsec, mono, real)

/-- **The clock's step assumption read on extension steps**: every step of the clock's reading (the
operation `"now"` of the extension named `clockExt.name`) satisfies `ReadingOk`, on the clock's state of the
machine before and after (`Robustness.ExtStepAssumption`: under every reading of a thread step as an
extension step; a thread step that changes nothing satisfies it). -/
def extReading [ElemExt clockExt] : DistCfg → DistCfg → Prop :=
  ExtStepAssumption (fun ext op _ σ e' σ' => ext = clockExt.name → op = "now" →
    ReadingOk (extLocal clockExt σ.world) (extLocal clockExt σ'.world) e')

/-- **The clock's environment assumption**: every reading satisfies `ReadingOk` (`extReading`); no
condition on crashes. -/
def EnvAssumption [ElemExt clockExt] : Assumption :=
  ⟨extReading, fun _ _ => True⟩

/-- **Every clock reading happens before real time `start + span`** (nanoseconds; `start` is the run's initial
real time). Real time advances only at readings (`clockExt`), so this bounds the run's length as far as any
program can observe it. A thread step that is not a reading, and every crash, satisfy it. -/
def RunWithin (start : Nat) (span : Rat) (s' : ClockLocal) : Prop :=
  ∀ (m : w64) (τ : Nat), s'.last = some (m, τ) → (τ : Rat) < (start : Rat) + span

def extRunWithin [ElemExt clockExt] (start : Nat) (span : Rat) : DistCfg → DistCfg → Prop :=
  ExtStepAssumption (fun ext op _ _ _ σ' => ext = clockExt.name → op = "now" →
    RunWithin start span (extLocal clockExt σ'.world))

/-- **The run-length assumption**: every reading within `span` of the run's start; no condition on crashes. -/
def RunAssumption [ElemExt clockExt] (start : Nat) (span : Rat) : Assumption :=
  ⟨extRunWithin start span, fun _ _ => True⟩

end env

/-- `ReadingCond` is the form S3 was approved in (2026-12-07, #90 7510106289; its monotonic bound tightened from
`2^62` to `2^60` on 2026-12-09, #90 7543894695), with the reading's components as projections. -/
theorem readingCond_eq : ∀ (prev : Option (w64 × Nat)) (x : ClockRead), ReadingCond prev x ↔
    ((∀ p, prev = some p → driftOk p (x.2.2.1, x.2.2.2)) ∧
      0 < sint.Z x.2.2.1 ∧ sint.Z x.2.2.1 < 2 ^ 60 ∧ time.wallMonoWindow x.1 ∧
      wallFloorSec ≤ sint.Z x.1 ∧ sint.Z x.1 < wallLimitSec)
  | _, (_, _, _, _) => Iff.rfl

end Clock

end Perennial

end

/-
Lean-first (no Rocq counterpart).

# The clock-drift condition [Trusted definition!]

`DriftOk rhoPpm log` is the condition the lease-timing statements assume of the clock readings of an
execution (etcd-grove#90, S3; `notes/lease-timing.md`): there is a non-decreasing real-time labelling
of the readings, in execution order, such that any two readings of one machine within one boot differ
by between `1 − ρ` and `1 + ρ` times the real time between them (`ρ = rhoPpm / 10⁶`). Its evidence,
and what it excludes, are in `examples/clockdrift/doc.go` (measured on configuration C, cited, or
assumed; ρ is pending Upamanyu's decision, #90 7460573631).

`log` is S2's global reading log (`clockLog`, Perennial branch `lease-clock`), one entry per reading
in execution order; `Reading` keeps of an entry only what the condition reads (the bridge from S2's
`ClockReading` is `ClockReading.toReading`, once S2 lands). Each `value` is a `CLOCK_MONOTONIC`
reading in nanoseconds.

**Real time is rational, given as integers over one denominator.** The labelling is `τ i / D`
nanoseconds for an integer `τ i` and a positive integer `D`. This is no stronger than a real labelling:
a finite prefix of the log gives a finite system of non-strict linear inequalities with rational
coefficients, and such a system has a real solution exactly when it has a rational one (its solution set
is a polyhedron defined over ℚ). The condition is stated of the whole list; the assumption
(`Clock.EnvAssumption`, S3) asks it of every prefix, which is what a reader of a prefix can use, and a
labelling of a list restricts to one of its prefix.
-/
module

@[expose] public section

namespace Perennial
namespace Clock

/-- What the drift condition reads of a clock reading: the machine, its boot, and the monotonic
value in nanoseconds. -/
structure Reading where
  machine : Nat
  boot : Nat
  value : Int

/-- One million: ρ and the margin are in parts per million. -/
def ppm : Int := 1000000

/-- `DriftOk rhoPpm log`: some non-decreasing rational labelling `τ i / D` of the readings bounds
every pair of readings of one machine in one boot:
`(1 − ρ)·(real time between them) ≤ (value difference) ≤ (1 + ρ)·(real time between them)`,
multiplied out by `10⁶·D`. -/
def DriftOk (rhoPpm : Int) (log : List Reading) : Prop :=
  ∃ (D : Int) (τ : Nat → Int), 0 < D ∧
    (∀ i j, i ≤ j → j < log.length → τ i ≤ τ j) ∧
    ∀ i j (ri rj : Reading), log[i]? = some ri → log[j]? = some rj → i ≤ j →
      ri.machine = rj.machine → ri.boot = rj.boot →
        (ppm - rhoPpm) * (τ j - τ i) ≤ ppm * D * (rj.value - ri.value) ∧
        ppm * D * (rj.value - ri.value) ≤ (ppm + rhoPpm) * (τ j - τ i)

end Clock
end Perennial

namespace Perennial
namespace Clock

/-- **The step form** of the drift condition: the same labelling, but the bound asked only of
*consecutive* readings of one machine in one boot (no reading of that machine and boot between
them). This is the form a semantics can check reading by reading, with real time recorded at
each reading (`notes/lease-timing-s5.md` §10); `driftOk_iff_step` (`DriftLemmas.lean`) shows it is
exactly as strong as `DriftOk`. -/
def DriftStepOk (rhoPpm : Int) (log : List Reading) : Prop :=
  ∃ (D : Int) (τ : Nat → Int), 0 < D ∧
    (∀ i j, i ≤ j → j < log.length → τ i ≤ τ j) ∧
    ∀ i j (ri rj : Reading), log[i]? = some ri → log[j]? = some rj → i < j →
      ri.machine = rj.machine → ri.boot = rj.boot →
      (∀ k (rk : Reading), i < k → k < j → log[k]? = some rk →
        ¬ (rk.machine = ri.machine ∧ rk.boot = ri.boot)) →
        (ppm - rhoPpm) * (τ j - τ i) ≤ ppm * D * (rj.value - ri.value) ∧
        ppm * D * (rj.value - ri.value) ≤ (ppm + rhoPpm) * (τ j - τ i)

end Clock
end Perennial

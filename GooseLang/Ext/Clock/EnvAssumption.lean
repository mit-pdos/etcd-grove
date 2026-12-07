/-
Lean-first (no Rocq counterpart).

# The clock's environment assumption: bounded drift [Trusted definition!]

`Clock.EnvAssumption` is the environment assumption (`Robustness/Statement.lean`, section "Environment
assumptions") on the clock readings of an execution (etcd-grove#90, S3; `notes/lease-timing-s3-packet.md`),
over S2's clock extension (`clockExt`, Perennial's `GooseLang/Ext/Clock/Impl.lean`): every step of a
reading (`time.now`, the extension's operation `"now"`) satisfies `ReadingOk`, read on the clock's state of
the machine before and after the step and on the reading's result:

* **drift** (`ρ = rho = 1/10`, `GooseLang/Ext/Clock/RealTime.lean`): if the reading is not its boot's first,
  its monotonic value `mono` and real time `τ'` and the boot's previous reading `(last, τ)` satisfy
  `(1 − ρ)(τ' − τ) ≤ mono − last ≤ (1 + ρ)(τ' − τ)` (`driftOk`; signed values). The real times are the ones
  S2's semantics records with each reading (`ClockLocal.lastReal`, `ClockReading.real`): model-only state that
  no program observes, which the reading chooses (any value at least the current real time). This is the
  **step form** of the drift condition, over consecutive readings of one machine and boot, as
  `Clock.DriftStepOk` (`Drift.lean`) with the recorded real times as its labelling; it gives the bound
  between any two readings of a boot (`EnvFacts.lean`'s `histOk_pair`, the step bounds added up), and
  `driftOk_iff_step` (`DriftLemmas.lean`) shows the step form no stronger than the whole-trace form `DriftOk`.
* **a reading Go's `time.Now` keeps** (`Now` stores the monotonic reading in its `Time` only when
  `mono ≠ 0` and the wall clock's seconds are in Go's window, `time.wallMonoWindow`, 1885 to 2157:
  Perennial's `time.Now.spec`): the monotonic value is positive and the wall clock's seconds are in the window.
  A `Time` without a monotonic reading is compared by the wall clock, which the semantics leaves arbitrary.

A thread step that is not a reading, and every crash, satisfy it (`Robustness.ExtStepAssumption`; the crash
part is `True`): it constrains only the values a reading returns (and its model-only real time), never
which program steps are taken. Its sanity facts (`EnvFacts.lean`): a perfect clock satisfies it, and from
every state a reading it allows exists, unless the boot's monotonic clock would have to pass `int64`'s
maximum (292 years after a reading near 0).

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

/-- **A reading step is allowed**: from the machine's clock state `s` to `s'`, with the result `e'`. If the
boot had a previous reading `(s.last, τ)` (`s.lastReal = some τ`), the new one `(s'.last, τ')` is within the
drift bound of it (`driftOk`, ρ = 10%); and the reading `(sec, nsec, mono)` that `e'` returns has a positive
monotonic value and its wall clock's seconds in Go's window (`time.wallMonoWindow`), so that `time.Now`
keeps the monotonic reading. -/
def ReadingOk (s s' : ClockLocal) (e' : Expr) : Prop :=
  (∀ τ τ', s.lastReal = some τ → s'.lastReal = some τ' → driftOk (s.last, τ) (s'.last, τ')) ∧
  (∀ (sec : w64) (nsec : w32) (mono : w64), e' = Val (PairV (PairV #sec #nsec) #mono) →
    0 < sint.Z mono ∧ time.wallMonoWindow sec)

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

end env

end Clock

end Perennial

end

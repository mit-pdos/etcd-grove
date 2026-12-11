/-
`time.Until(t)` (`time/time.go`) as a clock read with a linearization point (etcd-grove#90, S5;
`notes/lease-timing-s5.md` §10-§12): S2's `time.Until.spec` (Perennial branch `lease-clock/2026-12-06`,
5519c6f70) with the read's atomic update of `time.Now.atomicSpec` (`Spec/time/NowAtomic.lean`): Go's
`Until` reads the clock once (`runtimeNano()`, or `Now()` when `t` has no monotonic reading or in a
`synctest` bubble, which the model has not), and for a `t` with a monotonic reading the result is
`subMono(t.ext, runtimeNano() − startNano)`. Proved (`Proof/time/UntilAtomic.lean`) over the atomic
forms of its callees. Lean-first.
-/
module

public import Perennial.Proof.time
public import GooseLang.Ext.Clock.RealTime
public import GooseLang.Ext.Clock.EnvAssumption

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Clock

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- **`time.Until(t)`, a clock read** (S2's `time.Until.spec` with the read's atomic update, as
`time.Now.atomicSpec`); if `t` carries a monotonic reading, the result is `t`'s less the current
reading, `nanoOf mono − startNano`, saturated (`subMonoOf`). (#90 r51, ledger 2026-12-10 r51) If it carries none,
`Until` is `t.Sub(Now())` on the wall clocks (Perennial's `Time.Sub.spec`, wall branch): under S3's restriction of the
clock (`ClockStepSat ReadingCond`: `Now()`'s seconds before 2125, `wallLimitSec`), for a `t` (nanoseconds below a
second) whose seconds since year 1 (`secOf`) are at least 2125's, the result is positive. -/
abbrev time.Until.atomicSpec : Prop :=
  ∀ (r : w64) (t : time.Time) (Q : Nat → w64 → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ machineClockLb r ∗ readAU r Q }}
    (App (Val (@! time.Until)) (Val #t))
  {{ (d : w64), RET #d;
      ∃ (mono s : w64) (τ' : Nat), Q τ' mono ∗ machineClockLb mono ∗
        ⌜sint.Z r ≤ sint.Z mono⌝ ∗ globalAddr time.startNano ↦□ s ∗
        ⌜t.hasMono = true → d = time.subMonoOf t.ext' (time.nanoOf mono - s)⌝ ∗
        ⌜t.hasMono = false → ClockStepSat ReadingCond → sint.Z t.nsecOf < 1000000000 →
          wallLimitSec + 62135596800 ≤ sint.Z t.secOf → 0 < sint.Z d⌝ }}

end spec

end EtcdGrove
end Perennial

/-
`time.Now()` (`time/time.go`) as a clock read with a linearization point (etcd-grove#90, S5;
`notes/lease-timing-s5.md` §10-§12): S2's `time.Now.spec` (Perennial branch `lease-clock/2026-12-06`,
5519c6f70) with its `wp_clockNowAU` at the read: from a bound `r` of this machine's clock
(`machineClockLb`), a reading `mono ≥ r`, with the new bound, the global `startNano` `s`, and the
result's monotonic reading `mono − s`; and the caller's atomic update (`Clock.readAU r Q`: the real
time's authority, the boot's previous reading and the semantics' step conditions), which keeps `Q`.
Proved (`Proof/time/NowAtomic.lean`) from S2's `wp_clockNowAU`. Lean-first.
-/
module

public import Perennial.Proof.time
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

/-- **`time.Now()`, a clock read** (S2's `time.Now.spec` with the read's atomic update): a reading
`mono` at least the bound `r` held, at the real time `τ'`; the caller's update
keeps `Q τ' mono`; the result carries `mono − startNano` if it carries a monotonic reading. (#90, 2026-12-09,
ledger) With the reading's wall clock `sec` (seconds since the Unix epoch): the result carries a monotonic reading
when `mono ≠ 0` and `sec` is in Go's window (Perennial's `time.Now.spec`), and then `wall`'s seconds field is `sec`'s
seconds since 1885 (`sec + unixToInternal − wallToInternal`); under S3's restriction of the clock (`ClockStepSat
ReadingCond`), `sec` is in the window and before 2125 (`wallLimitSec`), and `mono` in `(0, 2^62)`. (#90 r51, ledger 2026-12-10 r51)
Its nanoseconds are below a second (`runtimeNow`'s `nsec`), as `Time.Sub.spec`'s wall branch asks. (#90 r57, ledger
2026-12-10 r57) Under S3, `sec` is also at or after 1970 (`wallFloorSec`). -/
abbrev time.Now.atomicSpec : Prop :=
  ∀ (r : w64) (Q : Nat → w64 → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ machineClockLb r ∗ readAU r Q }}
    (App (Val (@! time.Now)) (Val #()))
  {{ (t : time.Time), RET #t;
      ∃ (mono s : w64) (τ' : Nat), Q τ' mono ∗ machineClockLb mono ∗
        ⌜sint.Z r ≤ sint.Z mono⌝ ∗ globalAddr time.startNano ↦□ s ∗
        ⌜t.hasMono = true → t.ext' = mono - s⌝ ∗
        ∃ sec : w64, ⌜mono ≠ W64 0 → time.wallMonoWindow sec → t.hasMono = true⌝ ∗
          ⌜t.hasMono = true → uint.Z t.wallSec = sint.Z sec + 2682288000⌝ ∗
          ⌜ClockStepSat ReadingCond → time.wallMonoWindow sec ∧ sint.Z sec < wallLimitSec ∧
            0 < sint.Z mono ∧ sint.Z mono < 2 ^ 62 ∧
          wallFloorSec ≤ sint.Z sec⌝ ∗
          ⌜sint.Z t.nsecOf < 1000000000⌝ }}

end spec

end EtcdGrove
end Perennial

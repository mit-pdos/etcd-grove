/-
`time.now()` (the runtime's `time_now`, Perennial's model `TrustedCode/time.lean`: the clock
extension's reading) as a clock read with a linearization point (etcd-grove#90, S5;
`notes/lease-timing-s5.md` §12): S2's `time.now.spec` (Perennial branch `lease-clock/2026-12-06`,
5519c6f70) with the caller's atomic update at the read (`Clock.readAU r Q`, S2's `wp_clockNowAU`
update). Proved (`Proof/time/now_Atomic.lean`) from S2's `wp_clockNowAU`. Lean-first.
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

/-- **`time.now()`, a clock read**: some wall clock `(sec, nsec)`, `nsec` in `[0, 1e9)`, and a
monotonic reading `mono` at least the bound `r` held, at the real time `τ'`; the
caller's update keeps `Q τ' mono`; the new bound `mono`. (#90, 2026-12-09, ledger) Under S3's restriction of the
clock (`ClockStepSat ReadingCond`), what `ReadingCond` says of the reading: the wall clock's seconds are in Go's
window (`time.wallMonoWindow`) and before 2125 (`wallLimitSec`), and the monotonic value is in `(0, 2^62)`. (#90 r57,
ledger 2026-12-10 r57) And the wall clock's seconds at or after 1970 (`wallFloorSec`, S3's amended `ReadingCond`). -/
abbrev time.now.atomicSpec : Prop :=
  ∀ (r : w64) (Q : Nat → w64 → IProp GF),
  {{ machineClockLb r ∗ readAU r Q }}
    (App (Val (@! time.now)) (Val #()))
  {{ (sec : w64) (nsec : w32) (mono : w64), RET (PairV (PairV #sec #nsec) #mono);
      ⌜0 ≤ sint.Z nsec ∧ sint.Z nsec < 1000000000⌝ ∗ ⌜sint.Z r ≤ sint.Z mono⌝ ∗
      ⌜ClockStepSat ReadingCond → time.wallMonoWindow sec ∧ sint.Z sec < wallLimitSec ∧
        0 < sint.Z mono ∧ sint.Z mono < 2 ^ 62 ∧
          wallFloorSec ≤ sint.Z sec⌝ ∗
      machineClockLb mono ∗ ∃ τ' : Nat, Q τ' mono }}

end spec

end EtcdGrove
end Perennial

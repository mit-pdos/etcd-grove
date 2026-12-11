/-
`time.runtimeNow()` (Perennial's Go model of the runtime's `time_runtimeNow`: `now()`) as a clock
read with a linearization point (etcd-grove#90, S5; `notes/lease-timing-s5.md` §12): S2's
`time.runtimeNow.spec` with the caller's atomic update at the read (`Clock.readAU r Q`, as
`time.now.atomicSpec`). Proved (`Proof/time/runtimeNowAtomic.lean`). Lean-first.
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

/-- **`time.runtimeNow()`, a clock read**: `time.now.atomicSpec`'s reading. -/
abbrev time.runtimeNow.atomicSpec : Prop :=
  ∀ (r : w64) (Q : Nat → w64 → IProp GF),
  {{ machineClockLb r ∗ readAU r Q }}
    (App (Val (@! time.runtimeNow)) (Val #()))
  {{ (sec : w64) (nsec : w32) (mono : w64), RET (PairV (PairV #sec #nsec) #mono);
      ⌜0 ≤ sint.Z nsec ∧ sint.Z nsec < 1000000000⌝ ∗ ⌜sint.Z r ≤ sint.Z mono⌝ ∗
      ⌜ClockStepSat ReadingCond → time.wallMonoWindow sec ∧ sint.Z sec < wallLimitSec ∧
        0 < sint.Z mono ∧ sint.Z mono < 2 ^ 62 ∧
          wallFloorSec ≤ sint.Z sec⌝ ∗
      machineClockLb mono ∗ ∃ τ' : Nat, Q τ' mono }}

end spec

end EtcdGrove
end Perennial

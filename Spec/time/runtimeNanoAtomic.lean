/-
`time.runtimeNano()` (Perennial's Go model of the runtime's `time_runtimeNano`: `now()`'s monotonic
reading, `1` if not positive) as a clock read with a linearization point (etcd-grove#90, S5;
`notes/lease-timing-s5.md` §12): S2's `time.runtimeNano.spec` with the caller's atomic update at the
read (`Clock.readAU r Q`, as `time.now.atomicSpec`). Proved (`Proof/time/runtimeNanoAtomic.lean`).
Lean-first.
-/
module

public import Perennial.Proof.time
public import GooseLang.Ext.Clock.RealTime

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

/-- **`time.runtimeNano()`, a clock read**: `nanoOf mono` (positive) of a reading `mono` at least the
bound `r` held, the new bound; the caller's update keeps `Q τ' n mono`. -/
abbrev time.runtimeNano.atomicSpec : Prop :=
  ∀ (r : w64) (Q : Rat → Nat → w64 → IProp GF),
  {{ machineClockLb r ∗ readAU r Q }}
    (App (Val (@! time.runtimeNano)) (Val #()))
  {{ (x : w64), RET #x; ⌜0 < sint.Z x⌝ ∗
      ∃ (mono : w64) (τ' : Rat) (n : Nat), machineClockLb mono ∗
        ⌜sint.Z r ≤ sint.Z mono ∧ x = time.nanoOf mono⌝ ∗ Q τ' n mono }}

end spec

end EtcdGrove
end Perennial

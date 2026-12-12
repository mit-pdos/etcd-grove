/-
`time.Since(t)` (`time/time.go`) as a clock read with a linearization point (etcd-grove#90, S8b;
ledger 2026-12-11 pg50 (S8b), ruled by coordinator-E #84 7605693646): Perennial's `time.Since.spec` with the
read's atomic update of `time.Now.atomicSpec` (`Spec/time/NowAtomic.lean`), the mirror of
`time.Until.atomicSpec` (`Spec/time/UntilAtomic.lean`): Go's `Since` reads the clock once (`runtimeNano()`,
or `Now()` when `t` has no monotonic reading or in a `synctest` bubble, which the model has not), and for a
`t` with a monotonic reading the result is `subMono(runtimeNano() − startNano, t.ext)`. Proved
(`Proof/time/SinceAtomic.lean`) over the atomic forms of its callees. Lean-first.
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

/-- **`time.Since(t)`, a clock read** (Perennial's `time.Since.spec` with the read's atomic update, as
`time.Until.atomicSpec`): one read (`runtimeNano()` for a `t` with a monotonic reading, `Now()` otherwise).
The atomic/plain spec pair (as `Now`, `Until`) is the one accepted exception to one spec per function: the two are different contracts. Do not copy the pattern elsewhere. -/
abbrev time.Since.atomicSpec : Prop :=
  ∀ (r : w64) (t : time.Time) (Q : Nat → w64 → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ machineClockLb r ∗ readAU r Q }}
    (App (Val (@! time.Since)) (Val #t))
  {{ (d : w64), RET #d;
      ∃ (mono s : w64) (τ' : Nat), Q τ' mono ∗ machineClockLb mono ∗
        ⌜sint.Z r ≤ sint.Z mono⌝ ∗ globalAddr time.startNano ↦□ s ∗
        ⌜t.hasMono = true → d = time.subMonoOf (time.nanoOf mono - s) t.ext'⌝ }}

end spec

end EtcdGrove
end Perennial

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

/-- **`time.Now()`, a clock read** (S2's `time.Now.spec` with the read's atomic update): a reading
`mono` at least the bound `r` held, at the real time `τ'`; the caller's update
keeps `Q τ' mono`; the result carries `mono − startNano` if it carries a monotonic reading. -/
abbrev time.Now.atomicSpec : Prop :=
  ∀ (r : w64) (Q : Nat → w64 → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ machineClockLb r ∗ readAU r Q }}
    (App (Val (@! time.Now)) (Val #()))
  {{ (t : time.Time), RET #t;
      ∃ (mono s : w64) (τ' : Nat), Q τ' mono ∗ machineClockLb mono ∗
        ⌜sint.Z r ≤ sint.Z mono⌝ ∗ globalAddr time.startNano ↦□ s ∗
        ⌜t.hasMono = true → t.ext' = mono - s⌝ }}

end spec

end EtcdGrove
end Perennial

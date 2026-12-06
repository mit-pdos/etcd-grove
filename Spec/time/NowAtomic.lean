/-
`time.Now()` (`time/time.go`) as a clock read with a linearization point (etcd-grove#90, S5 stage A;
`notes/lease-timing-s5.md` §10-§11), in the shape of S2's `time.Now.spec` and `wp_clockNowAU`
(Perennial branch `lease-clock/2026-12-06`, 195c7a6bd): from a bound `r` of this machine's clock
(`machineClockLb`), a reading `mono ≥ r`, with the new bound, the global `startNano` `s`, and the
result's monotonic reading `mono − s`; and, as `wp_clockNowAU` at the read, the caller's atomic
update (`Clock.readAU r Q`: the real time's authority, the reading's place among the boot's
readings, the previous reading and S3's drift step to it), which keeps `Q`. Perennial's current
`time.Now.spec` says only "some `Time`". Interim: an axiom (`Proof/time/NowAtomicInterim.lean`)
until S2 (with S3's drift step) proves it. Lean-first.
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
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- **`time.Now()`, a clock read** (S2's `time.Now.spec` with the read's atomic update): a reading
`mono` at least the bound `r` held, at the real time `τ'`, the boot's `n`-th; the caller's update
keeps `Q τ' n mono`; the result carries `mono − startNano` if it carries a monotonic reading. -/
abbrev time.Now.atomicSpec : Prop :=
  ∀ (r : w64) (Q : Rat → Nat → w64 → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ machineClockLb r ∗ readAU r Q }}
    (App (Val (@! time.Now)) (Val #()))
  {{ (t : time.Time), RET #t;
      ∃ (mono s : w64) (τ' : Rat) (n : Nat), Q τ' n mono ∗ machineClockLb mono ∗
        ⌜sint.Z r ≤ sint.Z mono⌝ ∗ globalAddr time.startNano ↦□ s ∗
        ⌜t.hasMono = true → t.ext' = mono - s⌝ }}

end spec

end EtcdGrove
end Perennial

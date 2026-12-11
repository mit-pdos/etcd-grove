/-
`time.Time.Add` (`time/time.go`) with its monotonic reading (etcd-grove#90, S5 stage B: the tie from the
lessor's `refresh`, `expiry = Now().Add(extend + TTL)`, to its anchor, `notes/lease-timing-s5.md` §11 step 2).
Perennial's `time.Time.Add.spec` says only "some `Time`". Go's `Add`: when `t` carries a monotonic reading,
`te := t.ext + int64(d)` and, unless that wraps (`d < 0 ∧ te > t.ext` or `d > 0 ∧ te < t.ext`), `t.ext = te`,
else `stripMono`; `addSec` may also strip it (the wall seconds field); nothing sets the flag. So a result that
carries one comes from a `t` that carries one, at `t.ext + d`. (#90 r20, r43: any `d`) A result that lost `t`'s
reading has positive seconds since year 1 in `ext` (`stripMono` puts `t.sec()` there, at least `wallToInternal`, and
`addSec` adds `d`'s seconds, at least `-9223372037`, saturated): never the zero `Time`'s words. Proved over Perennial's translation
(`Proof/time/AddMonoInterim.lean`; an interim axiom until 2026-12-08, `notes/perennial-changes.md`).
Lean-first.
-/
module

public import Perennial.Proof.time

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- **`t.Add(d)` with its monotonic reading**: a result carrying a monotonic reading comes from a `t`
carrying one, and its reading is `t`'s plus `d` (`ext`, 64-bit, Go's `te := t.ext + int64(d)` kept only
when it does not wrap): as words, and as signed integers, with no wrap (2026-12-08, ledger: a saturated sum
strips the reading). (#90, 2026-12-09, ledger) And the other direction for a non-negative `d`: `t`'s reading is
kept when the result's wall clock stays in Go's window (`wall`'s 33-bit seconds field plus `d`'s seconds and the
nanoseconds' carry, at most one, below `2^33`: before 2157-03-16T12:56:32Z) and `t.ext + d` does not wrap (Go's
`addSec` and `Add` strip it otherwise). (#90 r23, ledger) A result that lost `t`'s reading, `d` not negative and
`t.ext + d` not wrapping, lost it in `addSec`: its wall is past Go's window, at least `wallToInternal + 2^33` seconds
since year 1 in `ext` (after 2157); (#90 r57, ledger 2026-12-10 r57) for a negative `d` too, as long as `wall`'s
seconds field plus `d` stays at least two seconds and `t.ext + d` does not wrap below either (`addSec`'s argument, `d`'s seconds and the carry, then keeps the
field non-negative, so a strip is past the window's end). (#90 r52, ledger 2026-12-10 r52) A `t` with nanoseconds below a second gives a
result with nanoseconds below a second (Go's `Add` normalizes them). -/
abbrev time.Time.Add.monoSpec : Prop :=
  ∀ (t : time.Time) (d : time.Duration),
    {{ (True : IProp GF) }}
      (App (Val (t @!! time.Time.ty @!! go!"Add")) (Val #d))
    {{ (t' : time.Time), RET #t';
        ⌜(t'.hasMono = true → t.hasMono = true ∧ t'.ext' = t.ext' + d ∧
            sint.Z t'.ext' = sint.Z t.ext' + sint.Z d) ∧
          (t.hasMono = true → 0 ≤ sint.Z d →
            uint.Z t.wallSec + sint.Z d / 1000000000 + 1 ≤ 2 ^ 33 - 1 →
            sint.Z t.ext' + sint.Z d < 2 ^ 63 → t'.hasMono = true) ∧
          (t.hasMono = true → t'.hasMono = false → 0 < sint.Z t'.ext') ∧
          (t.hasMono = true → 2000000000 ≤ uint.Z t.wallSec * 1000000000 + sint.Z d → t'.hasMono = false →
            sint.Z t.ext' + sint.Z d < 2 ^ 63 → -(2 ^ 63) ≤ sint.Z t.ext' + sint.Z d →
            59453308800 + 2 ^ 33 ≤ sint.Z t'.ext') ∧
          (sint.Z t.nsecOf < 1000000000 → sint.Z t'.nsecOf < 1000000000)⌝ }}

end spec

end EtcdGrove
end Perennial

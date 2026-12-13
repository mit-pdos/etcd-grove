/-
`(*Lease).refresh` (`server/lease/lease.go`). Lean-first (no Rocq counterpart); see
`Proof/go_etcd_io/etcd/server/v3/lease/InvLessor.lean`; the clock read: S5 stage A
(2026-12-06, `notes/lease-timing-s5.md` §11).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.InvLessor
public import Proof.go_etcd_io.etcd.server.v3.lease.SatArith
public import GooseLang.Ext.Clock.EnvAssumption

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.lease lease

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- `l.refresh(extend)`, with the lessor's half of `l.expiry` (the caller holds `le.mu`): sets the
expiry to `time.Now()` plus `extend` and the remaining TTL, under `l.expiryMu`. (S5 stage A,
2026-12-06) The `Now()` is a clock read: the caller's atomic update `readAU clockMinReading Q`
runs at it (its linearization point), and the post gives the reading as the anchor `a` of the new
expiry `e'` (`leaseAnchor (some a)`: the reading `a.mono` at real time `a.τ`, and `startNano` `a.s`),
with `Q a.τ a.mono`: the real time at which the clock reaches `e'` is at
least `realExpiry e' (some a)`. (lease-fix10, 2026-12-08) The duration added is `extend` plus the remaining TTL
in nanoseconds, saturated at the `int64` bounds (`addDurationSatZ`, `ttlDurationZ`), not wrapped. (2026-12-08,
ledger, #90 option (b)) Under S3's restriction of the clock (`ClockStepSat ReadingCond`), a new expiry with a
monotonic reading is, as an integer, the reading plus that sum (its monotonic value `ext' + s` is `a.mono + S`), and
the sum is not saturated (`S < MaxInt64`): Go's `Time.Add` strips the reading when `ext + S` overflows, and `ext =
mono − startNano ≥ 1`. So a saturated sum leaves the expiry without a monotonic reading. (#90, 2026-12-09, ledger)
Under S3, an in-class refresh keeps the reading: with `0 ≤ extend ≤ promoteDMax` and the TTL added in `[0,
946080000]` (fix12's `MaxLeaseTTL`), the new expiry has a monotonic reading (`inclass_keeps_mono`: S3's wall clock is
before 2125, so the expiry's stays in Go's window, and `ext + sum < 2^63`). (#90 r17, ledger) For a bound `r0` of the
clock the caller holds (`machineClockLb r0`), the reading is at least `r0` (`Promote`'s piled refresh: its reading
after the window's). (#90 r20, ledger 2026-12-09; r43: any `extend`) Under S3, with the TTL added not negative, the new
expiry's words are never the zero `Time`'s (`forever`): with a monotonic reading its wall word has the flag, without
one its seconds since year 1 are positive (`Time.Add.monoSpec`). What `lessorTimeMuT`'s primacy conjunct takes of
`Grant`'s and `Promote`'s refreshes. (#90 r23, ledger; r57: `extend` at least `−2^60`, ledger 2026-12-10 r57,
from S3's 1970 floor) Under S3, with `extend` at least `−2^60` ns and the TTL added not negative, a new
expiry without a monotonic reading whose monotonic sum did not overflow (`a.mono − s + sum < 2^63`) has its wall past
Go's window (at least `wallToInternal + 2^33` seconds since year 1, after 2157: `Add`'s `addSec` strip), (#90 r52,
ledger 2026-12-10 r52) its nanoseconds below a second (`Now`'s, normalized by `Add`): what
`Promote`'s class condition (no refresh overflowed its monotonic sum) gives the tie of a record without one. (#90 r24,
ledger) The persistent time receipt `⧖ m` is passed on raised by 20, the counted Go instructions the proof claims
(`Promote`'s count of its first loop; other callers pass `m = 0`). -/
abbrev lease.Lease.refresh.spec : Prop :=
  ∀ (l : Loc) (d : _root_.Perennial.time.Duration) (r t : w64) (dq1 dq2 : DFrac)
    (e : _root_.Perennial.time.Time) (r0 : w64) (Q : Nat → w64 → IProp GF) (m : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ ⧖ m ∗
      lsF go!"remainingTTL" l ↦{dq1} r ∗ lsF go!"ttl" l ↦{dq2} t ∗
      lsF go!"expiry" l ↦{DFrac.own (1 : Qp).half} e ∗
      sync.isRWMutexGuard (lsF go!"expiryMu" l) (leaseExpiry l) ∗ machineClockLb r0 ∗
      Clock.readAU clockMinReading Q }}
    (App (Val (l @!! go.GoType.PointerType Lease.ty @!! go!"refresh")) (Val #d))
  {{ RET #(); ⧖ (m + 20) ∗ lsF go!"remainingTTL" l ↦{dq1} r ∗ lsF go!"ttl" l ↦{dq2} t ∗
      ∃ (e' : _root_.Perennial.time.Time) (a : Clock.ClockAnchor),
        lsF go!"expiry" l ↦{DFrac.own (1 : Qp).half} e' ∗ leaseAnchor (some a) ∗ Q a.τ a.mono ∗
        ⌜sint.Z r0 ≤ sint.Z a.mono⌝ ∗
        ⌜e'.hasMono = true →
          e'.ext' = a.mono - a.s +
            W64 (addDurationSatZ (sint.Z d) (ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t))))⌝ ∗
        ⌜ClockStepSat Clock.ReadingCond → e'.hasMono = true →
          sint.Z e'.ext' + sint.Z a.s = sint.Z a.mono +
              addDurationSatZ (sint.Z d) (ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t))) ∧
            addDurationSatZ (sint.Z d) (ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t))) < maxI64⌝ ∗
        ⌜ClockStepSat Clock.ReadingCond → 0 ≤ sint.Z d → sint.Z d ≤ promoteDMax →
          0 ≤ sint.Z (if 0 < sint.Z r then r else t) → sint.Z (if 0 < sint.Z r then r else t) ≤ 946080000 →
          e'.hasMono = true⌝ ∗
        ⌜ClockStepSat Clock.ReadingCond → 0 ≤ sint.Z (if 0 < sint.Z r then r else t) →
          xv e' ≠ xv (zero_val _root_.Perennial.time.Time)⌝ ∗
        ⌜ClockStepSat Clock.ReadingCond → -(2 ^ 60) ≤ sint.Z d → 0 ≤ sint.Z (if 0 < sint.Z r then r else t) →
          e'.hasMono = false →
          sint.Z a.mono - sint.Z a.s +
              addDurationSatZ (sint.Z d) (ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t))) < 2 ^ 63 →
          59453308800 + 2 ^ 33 ≤ sint.Z e'.ext' ∧ sint.Z e'.nsecOf < 1000000000⌝ }}

end spec

end EtcdGrove
end Perennial

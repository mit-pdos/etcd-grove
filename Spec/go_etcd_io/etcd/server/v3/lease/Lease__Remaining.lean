/-
`(*Lease).Remaining` (`server/lease/lease.go`). Lean-first (no Rocq counterpart); the lease-read plan
(`notes/lease-read-plan.md`, 2026-10-31); the clock (S5 stage A, 2026-12-06, `notes/lease-timing-s5.md`
§11; ledger `notes/specs-only/ledger.md`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LeaseRealTime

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

/-- `l.Remaining()` (read-locks `l.expiryMu`), on any goroutine, with a right `T` to one of the lease's
expiry slots (`leaseSlotRight`: the level-0 token `levelTok leaseLvl`, or, lease-timing 2026-12-08, a loan
of the lessor's reader pool, `lessorLoan`, which `lessor.Expired` holds inside its read lock), with which
it borrows a reader slot of `l.expiryMu` from that pool (at most `2^30 - 1` live threads), `T` given back: the time until the expiry `e` it reads, off the clock
(`MaxInt64` if the expiry is unset). (S5 stage A) What it says of the clock, for an anchor `oa` the
caller holds (`leaseAnchor`): `remainingOf e oa d`, the result is positive, or real time has passed
`e`'s real-time expiry bound from `oa` (and `nx` is `false`). (nx, D1, E #84 7637478512, ledger 2026-12-11 nx) The
caller's no-expiry bit `nx`, with the premise `nx = true → leasesNoExpiry`: at `nx = true` the read is
`leasesNoExpiryUntil`'s (positive, no clock fact), at `false` a clock read; until 2026-12-11 split on
`leasesNoExpiry` itself. The caller may lend its share
of `l.expiry` (`oe`, at `e0`): then `e` is `e0`. (Lease timing stage B, 2026-12-08) And, for a bound `r` of the
clock the caller holds (`machineClockLb r`), the bound form `remainingLb e r d`: a positive result means `r` is
below the expiry's monotonic value, if it has one (or the bit `nx` is `true`); and the exact value
`remainingAt e r d` (§2.1 of `notes/lease-stage-b.md`, the sort's `Less`): under S3 (`xS3`), a monotonic expiry's
result is `e.ext + s − mono` for the reading `mono ≥ r` (saturated at `MinInt64`), the reading in `(0, 2^62)` (#90 r17). -/
abbrev lease.Lease.Remaining.spec : Prop :=
  ∀ (nx : Bool), (nx = true → leasesNoExpiry) → ∀ (γl : GName) (l : Loc) (oe : Option (DFrac × _root_.Perennial.time.Time))
    (oa : Option Clock.ClockAnchor) (r : w64) (T : IProp GF), leaseSlotRight γl T →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ isLeaseObj γl l ∗
      T ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ ∗ expiryFrag l oe ∗ leaseAnchor oa ∗ machineClockLb r }}
    (App (Val (l @!! go.GoType.PointerType Lease.ty @!! go!"Remaining")) (Val #()))
  {{ (d : _root_.Perennial.time.Duration), RET #d; T ∗ expiryFrag l oe ∗
      ∃ e : _root_.Perennial.time.Time, ⌜∀ p, oe = some p → p.2 = e⌝ ∗ remainingOf nx e oa d ∗
        remainingLb nx e r d ∗ remainingAt nx e r d }}

end spec

end EtcdGrove
end Perennial

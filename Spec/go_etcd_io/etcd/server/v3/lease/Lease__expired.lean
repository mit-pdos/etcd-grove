/-
`(*Lease).expired()` (`server/lease/lease.go:51-53`): `l.Remaining() <= 0`. Lean-first (no Rocq
counterpart). The spec the expiry loop uses (`findExpiredLeases`, `lessor.go:728-751`). A
trust-boundary axiom from prove-ps2-newlessor5 (2026-11-21) to S5 stage A (2026-12-06), now proved
over `Remaining.spec` (ledger `notes/specs-only/ledger.md`, 2026-12-06; `notes/lease-timing-s5.md` §11).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LeaseRealTime
public import Proof.go_etcd_io.etcd.server.v3.lease.NoExpiryCond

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

/-- **`l.expired()` of a lease of a lessor's map, under the lessor's lock** (`leaseMetaAt id l q e oa`,
the lock's share of the lease, at its expiry `e` and anchor `oa`): `Remaining()` (`lease.go:117-124`,
which read-locks `l.expiryMu` with a slot of the lease's pool: a right to one, `T`, and the thread bound,
as `Remaining.spec`) compared with `0`. If the result is `true`:
* the caller's no-expiry bit `nx` is false (`true` means the clock is past the lease's
  expiry while the program runs, which `leasesNoExpiry` excludes: its trust boundary,
  `lease.leasesNoExpiryUntil.spec`, at `Remaining`'s premise `nx = true → leasesNoExpiry`; nx, D1, ledger
  2026-12-11 nx: until then `leasesNoExpiry` false);
* (S5 stage A, 2026-12-06) real time has reached some `τn` (`realTimeLb τn`, persistent) at or past
  the lease's real-time expiry bound `realExpiry e oa` (`τ_a + (e.ext + s − mono_a)/(1 + ρ)` for the
  anchor reading `mono_a` at `τ_a`, `startNano` `s`), if it has one: the clock read that found the lease expired was at `τn`.
  (2026-12-07) The bound holds where the clock's readings satisfy S3's condition (`ClockStepSat Clock.ReadingCond`,
  the clock's step restriction; `notes/lease-timing-s5.md` §15);
* (#90 r44, ledger 2026-12-09 r44) the reading that found it expired: a bound `mono` of the clock with `time`'s
  `startNano` `s`, and under S3 a monotonic expiry's value `e.ext + s` at most `mono`, itself below `2^62`
  (`lessor.Expired`'s seal: the clock past the record, `xClockPast`); (#90 r45, ledger 2026-12-09 r45) for a
  monotonic expiry, that reading is a reading of this boot at a real time `τm` real time has reached
  (`Clock.bootReading (mono, τm)`, `realTimeLb τm`), against which the seal bounds its entry's `E`.
(#90 r51, ledger 2026-12-10 r51) Under S3 an expiry without a monotonic reading found expired is before 2125 on the
wall clock (`¬ xWallT e`: `time.Until`'s wall branch), (#90 r53, ledger 2026-12-10 r53) and is not the zero time
(`IsZero`: `Remaining` returns `MaxInt64`).
If the result is `false` (lease timing stage B, 2026-12-08: the bound form, for `Renew`'s re-check and the
seal): for a bound `r` of the clock the caller holds (`machineClockLb r`), `notExpiredLb e r` (`r` is below the
expiry's monotonic value `e.ext + startNano`, if it has one; or the bit `nx` is `true`).

(#90 lease timing, D1 (a) P3a1) The bit's premise is the shared no-expiry condition `noExpiryCond start cap`
(`leasesNoExpiry`, or the run bound with the TTL cap), with the tie `remCondTie` for the share it lends.
Proved (`Proof/go_etcd_io/etcd/server/v3/lease/Lease__expired.lean`) over `RemainingCond.spec`; until
S5 stage A an axiom, whose clock content `time.Until.atomicSpec` now gives
(`notes/axiom-review/lease-expired-payload.md`). -/
abbrev lease.Lease.expired.spec : Prop :=
  ∀ (start : Nat) (cap nx : Bool), (nx = true → lease.noExpiryCond start cap) →
  ∀ (γl : GName) (l : Loc) (id : w64) (q : Qp) (e : _root_.Perennial.time.Time)
    (oa : Option Clock.ClockAnchor) (r : w64) (T : IProp GF), leaseSlotRight γl T →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ isLeaseObj γl l ∗
      leaseMetaAt γl id l q e oa ∗ T ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ ∗ machineClockLb r ∗
      lease.remCondTie cap nx (some (DFrac.own q.half, e)) }}
    (App (Val (l @!! go.GoType.PointerType Lease.ty @!! go!"expired")) (Val #()))
  {{ (b : Bool), RET #b; leaseMetaAt γl id l q e oa ∗ T ∗
      ⌜b = true → nx = false⌝ ∗
      ((⌜b = false⌝ ∗ notExpiredLb nx e r) ∨ ∃ τn : Nat, realTimeLb τn ∗
        ⌜ClockStepSat Clock.ReadingCond → ∀ E, realExpiry e oa = some E → E ≤ (τn : Rat)⌝ ∗
        ∃ s mono : w64, globalAddr _root_.Perennial.time.startNano ↦□ s ∗ machineClockLb mono ∗
          ⌜xS3 → e.hasMono = true → sint.Z e.ext' + sint.Z s ≤ sint.Z mono ∧ sint.Z mono < 2 ^ 62⌝ ∗
          ⌜xS3 → e.hasMono = false → ¬ xWallT e ∧ ¬ (e.wall' = W64 0 ∧ e.ext' = W64 0)⌝ ∗
          (⌜e.hasMono = false⌝ ∨ ∃ τm : Nat, realTimeLb τm ∗ Clock.bootReading (GF := GF) (mono, τm))) }}

end spec

end EtcdGrove
end Perennial

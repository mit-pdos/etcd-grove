/-
`(*lessor).Expired` (`server/lease/lessor.go`, lease-fix5, etcd-grove#90, 2026-12-08). Lean-first (no
Rocq counterpart); see `Proof/go_etcd_io/etcd/server/v3/lease/InvLessor.lean` and
`notes/lease-fix5-race.md`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.InvLessor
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

/-- **`le.Expired(id)`** (lease-fix5, 2026-12-08): read-locked, the lease map's lease of `id` and, if
there is one, its `expired()` (`Remaining() <= 0`), both under the lock, so that no `Renew`'s locked
check-and-refresh falls between them (`notes/lease-fix5-race.md`). In `Lookup`'s vocabulary (a reader
slot `lessorRd` and a lower bound `m` of the lessor's history), with the loan of the lessor's reader pool
the slot was borrowed for (`lessorLoan`; lease-timing, 2026-12-08: the thread's level-0 token is the lessor
pool's, so `Lease.expired` borrows the lease's expiry slot with the loan, `leaseSlotRight`,
`notes/lease-fix5-race.md` "Levels"), and the thread bound. The result:
* `false`, or the lease map of an index no earlier than `m` has a lease `l` of `id`
  (`leaseLiveFrom`), as `Lookup`'s second disjunct;
* if `true`, the deployment premise `leasesNoExpiry` is false (`Lease.expired`'s first fact), and
  real time has reached some `τn` (`realTimeLb τn`) at or past that lease's real-time expiry bound
  as the lessor held it at the read (`leaseMetaAt id l q e oa`, `realExpiry e oa`), where the clock's readings
  satisfy S3's condition (`ClockStepSat Clock.ReadingCond`), as `Lease.expired`'s; the read's `e`
  and `oa` are existentially quantified, as no persistent fact outside the lock names them. -/
abbrev lease.lessor.Expired.spec : Prop :=
  ∀ (lp : Loc) (γl : GName) (id : w64) (m : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ lessorInv lp γl ∗
      lessorRd lp γl ∗ lessorLb γl m ∗ lessorLoan γl ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ }}
    (App (Val (lp @!! go.GoType.PointerType lessor.ty @!! go!"Expired")) (Val #id))
  {{ (b : Bool), RET #b; lessorRd lp γl ∗ lessorLoan γl ∗
      ⌜b = true → ¬ leasesNoExpiry⌝ ∗
      (⌜b = false⌝ ∨ ∃ l : Loc, isLeaseObj γl l ∗ leaseLiveFrom γl m id l ∗
        ∃ (τn : Nat) (e : _root_.Perennial.time.Time) (oa : Option Clock.ClockAnchor),
          realTimeLb τn ∗ ⌜ClockStepSat Clock.ReadingCond → ∀ E, realExpiry e oa = some E → E ≤ (τn : Rat)⌝) }}

end spec

end EtcdGrove
end Perennial

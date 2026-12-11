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
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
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
* if `true`, the lessor's no-expiry bit `nx` (`lessorNx γl nx`) is false (`Lease.expired`'s first fact; nx, D1), and
  real time has reached some `τn` (`realTimeLb τn`) at or past that lease's real-time expiry bound
  as the lessor held it at the read (`leaseMetaAt id l q e oa`, `realExpiry e oa`), where the clock's readings
  satisfy S3's condition (`ClockStepSat Clock.ReadingCond`), as `Lease.expired`'s; the read's `e`
  and `oa` are existentially quantified, as no persistent fact outside the lock names them;
* (#90 r44, ledger 2026-12-09 r44; `notes/lease-stage-b.md` §2.1, M1) **the seal**, minted under the read lock
  with one later credit (`£ 1`) for a caller's lower bound `c` of the lessor's epoch (`epochLb γl c`): unless
  S3 fails (#90 r53, ledger 2026-12-10 r53: until then also a record without a monotonic reading and a wall clock
  before 2125; the tie keeps every such record past Go's window while leases expire, `lessorTimeMuT_wallAny`, and one
  at or past 2125 is never found expired, `time.Until`'s wall branch), the lease's segment of an epoch
  `ε ≥ c` is sealed (`sealed`, persistent: no entry follows it in `ε`'s segment) at its last entry `x` of `ε`,
  the record's monotonic value (`x.m = e.ext + startNano`), with the history `h` it is the last entry of, real time
  `τn` past the entry's real-time bound (`x.E ≤ τn`: #90 r45, ledger 2026-12-09 r45, H1, by the entry's anchor and
  `expired()`'s reading, both readings of this boot, `entry_reach_le`); and the
  segment's first entry `x0` is the epoch's first, a `.promote` (the lease was live when `ε` began: `□ lessorWp`,
  the epoch's recorded start `epochStart` with its reading, and the seal at least the start's floor), or a
  `.grant` of `ε` (`□ lessorWg` at a bound `τ0` of its reading's real time, #90 pg89, ledger pg85 G1). (#90 pg91, ledger pg90 U2)
The seal's and the grant's TTL records (`ttlRec`), and under S3 the grant's deadline (its reading plus its TTL). -/
abbrev lease.lessor.Expired.spec : Prop :=
  ∀ (nx : Bool), (nx = true → leasesNoExpiry) → ∀ (lp : Loc) (γl : GName) (id : w64) (m c : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ lessorInv lp γl ∗
      lessorRd lp γl ∗ lessorLb γl m ∗ lessorLoan γl ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ ∗
      epochLb γl c ∗ £ 1 ∗ lessorNx γl nx }}
    (App (Val (lp @!! go.GoType.PointerType lessor.ty @!! go!"Expired")) (Val #id))
  {{ (b : Bool), RET #b; lessorRd lp γl ∗ lessorLoan γl ∗
      ⌜b = true → nx = false⌝ ∗
      (⌜b = false⌝ ∨ ∃ l : Loc, isLeaseObj γl l ∗ leaseLiveFrom γl m id l ∗
        ∃ (τn : Nat) (e : _root_.Perennial.time.Time) (oa : Option Clock.ClockAnchor),
          realTimeLb τn ∗ ⌜ClockStepSat Clock.ReadingCond → ∀ E, realExpiry e oa = some E → E ≤ (τn : Rat)⌝ ∗
          (⌜¬ xS3⌝ ∨
            ∃ (ε : Nat) (x : XEntry) (h : List XEntry), ⌜c ≤ ε⌝ ∗ sealed γl id ε (segIdx h ε) x ∗
              xhistLb γl id h ∗ ⌜lastInEpoch h ε = some x⌝ ∗ ⌜x.E ≤ (τn : Rat)⌝ ∗ ttlRec γl id x.t ∗
              (∃ s0 : w64, globalAddr _root_.Perennial.time.startNano ↦□ s0 ∗
                ⌜x.m = sint.Z e.ext' + sint.Z s0⌝) ∗
              ∃ x0 : XEntry, ⌜segFirst h ε = some x0⌝ ∗
                ((∃ (τs : Rat) (ms D : Int),
                    ⌜x0.kind = .promote ∧ firstInEpoch h ε = some x0 ∧ floorOk τs D x⌝ ∗
                    □ lessorWp γl id ε ∗ epochStart γl ε τs ms D) ∨
                  (∃ τ0 : Rat, ⌜x0.kind = .grant ∧ τ0 ≤ (x0.a.2 : Rat) ∧
                      (xS3 → sint.Z x0.a.1 + x0.t * 1000000000 ≤ x0.m)⌝ ∗
                    □ lessorWg γl id ε τ0 ∗ ttlRec γl id x0.t)))) }}

end spec

end EtcdGrove
end Perennial

/-
`leasesByExpiry.Less` (`server/lease/lease.go`). Lean-first (no Rocq counterpart); the lease-read plan
(`notes/lease-read-plan.md`, 2026-10-31).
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

/-- `le.Less(i, j)` on the slice `sl` of the leases `ls` of the lessor of `γl`, `i`, `j` in range,
on any goroutine with the level-0 token of the leases' leveled pools (`levelTok leaseLvl`;
`Remaining()` of each, at most `2^30 - 1` live threads): the answer `le[i].Remaining() <
le[j].Remaining()`, read off the clock. (Lease timing stage B, §2.2, 2026-12-09, the ledger's entry) The caller
may lend shares of the leases' `expiry` (`oe k` for the lease at index `k`: then the expiries read are those, `ea`
and `eb`) and holds a bound `t` of the clock; the answer compares the two `Remaining()` results `da`, `db`, read at
`t ≤ u ≤ v` (the second call is passed the first's reading), each, under S3 (`xS3`), its expiry's monotonic value
less its reading (`remainingAt`'s value, saturated at `MinInt64`). (nx, D1, 2026-12-11: both calls are `Remaining`'s
spec at `nx = false`, which reads the clock whatever the deployment; until then the post had a second arm, the
deployment premise `leasesNoExpiry`, which no caller used.) -/
abbrev lease.leasesByExpiry.Less.spec : Prop :=
  ∀ (γl : GName) (sl : GoSlice) (ls : List Loc) (dq : DFrac) (i j : w64) (a b : Loc)
    (oe : Nat → Option (DFrac × _root_.Perennial.time.Time)) (t : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ sl ↦*{dq} ls ∗
      ([∗list] l ∈ ls, isLeaseObj γl l) ∗ levelTok leaseLvl ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ ∗
      ([∗list] k ↦ x ∈ ls, expiryFrag x (oe k)) ∗ machineClockLb t ∗
      ⌜0 ≤ sint.Z i ∧ 0 ≤ sint.Z j ∧ ls[sint.nat i]? = some a ∧ ls[sint.nat j]? = some b⌝ }}
    (App (App (Val (sl @!! leasesByExpiry.ty @!! go!"Less")) (Val #i)) (Val #j))
  {{ (r : Bool), RET #r; sl ↦*{dq} ls ∗ levelTok leaseLvl ∗ ([∗list] k ↦ x ∈ ls, expiryFrag x (oe k)) ∗
      ∃ ea eb : _root_.Perennial.time.Time,
        ⌜∀ p, oe (sint.nat i) = some p → p.2 = ea⌝ ∗ ⌜∀ p, oe (sint.nat j) = some p → p.2 = eb⌝ ∗
        (∃ sa sb u v da db : w64,
          globalAddr _root_.Perennial.time.startNano ↦□ sa ∗
          globalAddr _root_.Perennial.time.startNano ↦□ sb ∗ machineClockLb v ∗
          ⌜sint.Z t ≤ sint.Z u ∧ sint.Z u ≤ sint.Z v ∧ r = decide (sint.Z da < sint.Z db) ∧
            (xS3 → ea.hasMono = true → sint.Z da = max (sint.Z ea.ext' + sint.Z sa - sint.Z u) minI64) ∧
            (xS3 → eb.hasMono = true → sint.Z db = max (sint.Z eb.ext' + sint.Z sb - sint.Z v) minI64)⌝) }}

end spec

end EtcdGrove
end Perennial

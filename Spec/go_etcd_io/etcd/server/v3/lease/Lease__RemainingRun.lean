/-
`(*Lease).Remaining` for etcd-dist (#90 lease timing, D1 (a) P2, E's ruling): `Lease.Remaining.spec` with its
premise `nx = true → leasesNoExpiry` replaced by the run bound `ClockStepSat (etcdLeaseRS start)` and the cluster's
TTL cap (`cap = true`), plus, at `nx = true`, the expiry's anchor (`remRunTie`). Its proof uses
`lease.Remaining_pos` instead of the axiom `lease.leasesNoExpiryUntil.wp_proof`. Untrusted.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.Lease__Remaining
public import Spec.go_etcd_io.etcd.server.v3.lease.Remaining_pos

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

/-- **The anchor a no-expiry `Remaining` call needs** (`nx = true`): the caller lends its share of `l.expiry` (at
`e`, `oe = some (dq, e)`, as `Lease.expired` does under `le.mu`), and holds, for `e`, an entry's anchor `b`
(`xAnchor`, from `lease.xhistLb_ext`), the `startNano` `s`, the entry's TTL `t`, at the cap when the cluster's
`cap` is set (`srv_xhist_ttl_nx`), and its monotonic value `m` past `b` by `t` (`xhistLb_ext`), tied to `e`'s words
when `e` is set (the lessor's expiry tie `xTie`: a monotonic reading, `m = ext + s`), or, for a record without a
monotonic reading, its wall past Go's window (`xWall`, `xTie_capped`'s second arm at `cap = true`: #90 D1 (a) P3a2f).
The zero time (`forever`, which `Remaining` answers without reading the clock) needs no anchor (#90 D1 (a) P3a2f: a
`forever` record may have no history). At `nx = false`, nothing. -/
def remRunTie (cap nx : Bool) (oe : Option (DFrac × _root_.Perennial.time.Time)) : IProp GF :=
  iprop(⌜nx = false⌝ ∨ ∃ (dq : DFrac) (e : _root_.Perennial.time.Time), ⌜oe = some (dq, e)⌝ ∗
    (⌜e.wall' = W64 0 ∧ e.ext' = W64 0⌝ ∨
      ∃ (b : w64 × Nat) (s : w64) (t m : Int), xAnchor b ∗ globalAddr _root_.Perennial.time.startNano ↦□ s ∗
        ⌜cap = true → t = 946080000⌝ ∗ ⌜sint.Z b.1 + t * 1000000000 ≤ m⌝ ∗
        ⌜(e.hasMono = true ∧ m = sint.Z e.ext' + sint.Z s) ∨ (e.hasMono = false ∧ xWall (xv e))⌝))


/-- **`l.Remaining()` in a run of etcd-dist**: `Lease.Remaining.spec`, with the premise at `nx = true` the run's
clock restriction `etcdLeaseRS start` and the cluster's TTL cap (`cap = true`) instead of `leasesNoExpiry`, and the
anchor `remRunTie cap nx oe` in the precondition. The postcondition is `Remaining.spec`'s. -/
abbrev lease.Lease.RemainingRun.spec : Prop :=
  ∀ (start : Nat) (cap nx : Bool), (nx = true → ClockStepSat (etcdLeaseRS start) ∧ cap = true) →
  ∀ (γl : GName) (l : Loc) (oe : Option (DFrac × _root_.Perennial.time.Time))
    (oa : Option Clock.ClockAnchor) (r : w64) (T : IProp GF), leaseSlotRight γl T →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ isLeaseObj γl l ∗
      T ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ ∗ expiryFrag l oe ∗ leaseAnchor oa ∗ machineClockLb r ∗
      remRunTie cap nx oe }}
    (App (Val (l @!! go.GoType.PointerType Lease.ty @!! go!"Remaining")) (Val #()))
  {{ (d : _root_.Perennial.time.Duration), RET #d; T ∗ expiryFrag l oe ∗
      ∃ e : _root_.Perennial.time.Time, ⌜∀ p, oe = some p → p.2 = e⌝ ∗ remainingOf nx e oa d ∗
        remainingLb nx e r d ∗ remainingAt nx e r d }}

end spec

end EtcdGrove
end Perennial

/-
`(*Lease).Remaining` at the shared no-expiry condition (#90 lease timing, D1 (a) P3a1, the coordinator's ruling:
one expiry path for every example): `Lease.Remaining.spec` with its premise `nx = true → leasesNoExpiry` widened to
`nx = true → lease.noExpiryCond start cap` (`leasesNoExpiry`, or the run bound with the TTL cap), and the anchor the
right disjunct needs (`lease.remCondTie`). Proved over `Remaining.spec` (left disjunct: the axiom
`lease.leasesNoExpiryUntil.wp_proof`) and `RemainingRun.spec` (right: `lease.Remaining_pos`). Untrusted.
-/
module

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

/-- `l.Remaining()` as `Lease.Remaining.spec`, at the bit `nx` justified by `noExpiryCond start cap`, with the
tie `remCondTie cap nx oe` (`leasesNoExpiry`, or `remRunTie`). -/
abbrev lease.Lease.RemainingCond.spec : Prop :=
  ∀ (start : Nat) (cap nx : Bool), (nx = true → lease.noExpiryCond start cap) →
  ∀ (γl : GName) (l : Loc) (oe : Option (DFrac × _root_.Perennial.time.Time))
    (oa : Option Clock.ClockAnchor) (r : w64) (T : IProp GF), leaseSlotRight γl T →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ isLeaseObj γl l ∗
      T ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ ∗ expiryFrag l oe ∗ leaseAnchor oa ∗ machineClockLb r ∗
      lease.remCondTie cap nx oe }}
    (App (Val (l @!! go.GoType.PointerType Lease.ty @!! go!"Remaining")) (Val #()))
  {{ (d : _root_.Perennial.time.Duration), RET #d; T ∗ expiryFrag l oe ∗
      ∃ e : _root_.Perennial.time.Time, ⌜∀ p, oe = some p → p.2 = e⌝ ∗ remainingOf nx e oa d ∗
        remainingLb nx e r d ∗ remainingAt nx e r d }}

end spec

end EtcdGrove
end Perennial

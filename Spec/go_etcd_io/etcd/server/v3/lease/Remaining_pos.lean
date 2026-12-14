/-
`time.Until` of a lease's set expiry is positive, over the run bound (#90 lease timing, D1 (a) P2, E's ruling): the
triple of `lease.leasesNoExpiryUntil.spec` (`LeasesNoExpiryUntil.lean`), with its premise `leasesNoExpiry` replaced by
what makes it true in a run of etcd-dist (`/shared/tmp/lease-d1a-packet.md` §4): the expiry's anchor, the TTL tie,
the run's clock restriction `ClockStepSat (etcdLeaseRS start)` and `extend ≥ 0`. A theorem, not an axiom
(`Proof/…/lease/Remaining_pos.lean`); for dist only (the single-member examples keep the axiom). Untrusted.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.InvLessor
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.ClockStartLb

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
variable [package_sem : time.Assumptions]

/-- **Under the run bound, `time.Until` of an anchored lease expiry is positive** (packet §4, "The fact"). The
expiry `e` (set, with a monotonic reading) is at the monotonic value `m = e.ext + s` (`s` the `startNano`, the lessor's
expiry tie `xTie`); its entry's anchor `b` is a reading of this boot (`xAnchor`), with `b.mono + t·10⁹ ≤ m` (an
entry's deadline is past its anchor by its TTL: `extend ≥ 0`, `lease.xhistLb_ext`), and the TTL `t` is etcd's
`MaxLeaseTTL` (the TTL tie, `srv_xhist_ttl_nx` at `cap = true`). Under the run's clock restriction
`etcdLeaseRS start` (every reading at or after `start` and before `start + leaseRunSpan`, with S3's drift),
`Until`'s reading `r` has `r.mono − b.mono < MaxLeaseTTL·10⁹` (`lease.remaining_pos_pair`), so the result is
positive. (#90 D1 (a) P3a2f) Or the expiry has no monotonic reading and its wall is past Go's window (`xWall`, past
2157): `Until` is then `time.Until`'s wall branch, positive under S3 (`ReadingCond`'s readings before 2125, from
`etcdLeaseRS start`; `xWallT_of_xWall`). -/
abbrev lease.Remaining_pos.spec : Prop :=
  ∀ (start : Nat), ClockStepSat (etcdLeaseRS start) →
  ∀ (l : Loc) (dq : DFrac) (e : _root_.Perennial.time.Time) (b : w64 × Nat) (s : w64) (t m : Int),
  t = 946080000 → sint.Z b.1 + t * 1000000000 ≤ m →
  (e.hasMono = true ∧ m = sint.Z e.ext' + sint.Z s) ∨ (e.hasMono = false ∧ xWall (xv e)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ lsF go!"expiry" l ↦{dq} e ∗
      ⌜¬ (e.wall' = W64 0 ∧ e.ext' = W64 0)⌝ ∗ xAnchor b ∗ globalAddr _root_.Perennial.time.startNano ↦□ s }}
    (App (Val (@! time.Until)) (Val #e))
  {{ (d : w64), RET #d; lsF go!"expiry" l ↦{dq} e ∗ ⌜0 < sint.Z d⌝ }}

end spec

end EtcdGrove
end Perennial

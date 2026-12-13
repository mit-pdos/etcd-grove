/-
`(*Lease).refreshKeepLater` (`server/lease/lease.go`; the etcd fork's renewal fix, `lease-fix3/2026-12-07`
`8604c13`, lease timing S5 stage B, #90). Lean-first (no Rocq counterpart); see `Lease__refresh.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.InvLessor
public import Proof.go_etcd_io.etcd.server.v3.lease.SatArith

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

/-- `l.refreshKeepLater()`, with the lessor's half of `l.expiry` (the caller holds `le.mu`): `refresh(0)`
that never moves the expiry earlier. It reads the clock (the caller's atomic update `readAU clockMinReading Q`
runs at it, as `refresh`'s) and computes `n = Now().Add(remaining TTL)`; under `l.expiryMu` it stores `n`
only if `n.After(e)` (Perennial's exact `Time.after`), so the new expiry `e'` is the later of the two. The
post gives the reading as the anchor `a` of `n` (the anchor of `e'` when `e'` is `n`; otherwise `e'` is `e`,
whose anchor the caller kept). (lease-fix10, 2026-12-08) The remaining TTL in nanoseconds saturates at the `int64`
bounds (`ttlDurationZ`), not wrapped. (#90 r33, ledger 2026-12-09) `Lease.refresh.spec`'s S3 posts at `extend = 0`, over
the new reading's time `n` (stored or not): with a monotonic reading the sum is exact and not saturated; with the
TTL added in fix12's cap it has one; with the TTL added not negative it is not `forever`, and without one, its
monotonic sum not overflowed, its wall is past Go's window. What `Renew`'s append (`lessorTimeMuT_renew`) asks. -/
abbrev lease.Lease.refreshKeepLater.spec : Prop :=
  ∀ (l : Loc) (r t : w64) (dq1 dq2 : DFrac)
    (e : _root_.Perennial.time.Time) (Q : Nat → w64 → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      lsF go!"remainingTTL" l ↦{dq1} r ∗ lsF go!"ttl" l ↦{dq2} t ∗
      lsF go!"expiry" l ↦{DFrac.own (1 : Qp).half} e ∗
      sync.isRWMutexGuard (lsF go!"expiryMu" l) (leaseExpiry l) ∗ Clock.readAU clockMinReading Q }}
    (App (Val (l @!! go.GoType.PointerType Lease.ty @!! go!"refreshKeepLater")) (Val #()))
  {{ RET #(); lsF go!"remainingTTL" l ↦{dq1} r ∗ lsF go!"ttl" l ↦{dq2} t ∗
      ∃ (n : _root_.Perennial.time.Time) (a : Clock.ClockAnchor),
        lsF go!"expiry" l ↦{DFrac.own (1 : Qp).half}
          (if _root_.Perennial.time.Time.after n e then n else e) ∗
        leaseAnchor (some a) ∗ Q a.τ a.mono ∗
        ⌜n.hasMono = true →
          n.ext' = a.mono - a.s + W64 (ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t)))⌝ ∗
        ⌜ClockStepSat Clock.ReadingCond → n.hasMono = true →
          sint.Z n.ext' + sint.Z a.s = sint.Z a.mono + ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t)) ∧
            ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t)) < maxI64⌝ ∗
        ⌜ClockStepSat Clock.ReadingCond → 0 ≤ sint.Z (if 0 < sint.Z r then r else t) →
          sint.Z (if 0 < sint.Z r then r else t) ≤ 946080000 → n.hasMono = true⌝ ∗
        ⌜ClockStepSat Clock.ReadingCond → 0 ≤ sint.Z (if 0 < sint.Z r then r else t) →
          xv n ≠ xv (zero_val _root_.Perennial.time.Time)⌝ ∗
        ⌜ClockStepSat Clock.ReadingCond → 0 ≤ sint.Z (if 0 < sint.Z r then r else t) → n.hasMono = false →
          sint.Z a.mono - sint.Z a.s + ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t)) < 2 ^ 63 →
          59453308800 + 2 ^ 33 ≤ sint.Z n.ext' ∧ sint.Z n.nsecOf < 1000000000⌝ }}

end spec

end EtcdGrove
end Perennial

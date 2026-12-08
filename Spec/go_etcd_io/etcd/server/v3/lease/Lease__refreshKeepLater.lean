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
bounds (`ttlDurationZ`), not wrapped. -/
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
          n.ext' = a.mono - a.s + W64 (ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t)))⌝ }}

end spec

end EtcdGrove
end Perennial

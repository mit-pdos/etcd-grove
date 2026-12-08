/-
`(*Lease).refresh` (`server/lease/lease.go`). Lean-first (no Rocq counterpart); see
`Proof/go_etcd_io/etcd/server/v3/lease/InvLessor.lean`; the clock read: S5 stage A
(2026-12-06, `notes/lease-timing-s5.md` §11).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.InvLessor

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

/-- `l.refresh(extend)`, with the lessor's half of `l.expiry` (the caller holds `le.mu`): sets the
expiry to `time.Now()` plus `extend` and the remaining TTL, under `l.expiryMu`. (S5 stage A,
2026-12-06) The `Now()` is a clock read: the caller's atomic update `readAU clockMinReading Q`
runs at it (its linearization point), and the post gives the reading as the anchor `a` of the new
expiry `e'` (`leaseAnchor (some a)`: the boot's `a.n`-th reading, `a.mono` at real time `a.τ`, and
`startNano` `a.s`), with `Q a.τ a.n a.mono`: the real time at which the clock reaches `e'` is at
least `realExpiry e' (some a)`. -/
abbrev lease.Lease.refresh.spec : Prop :=
  ∀ (l : Loc) (d : _root_.Perennial.time.Duration) (r t : w64) (dq1 dq2 : DFrac)
    (e : _root_.Perennial.time.Time) (Q : Rat → Nat → w64 → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      lsF go!"remainingTTL" l ↦{dq1} r ∗ lsF go!"ttl" l ↦{dq2} t ∗
      lsF go!"expiry" l ↦{DFrac.own (1 : Qp).half} e ∗
      sync.isRWMutexGuard (lsF go!"expiryMu" l) (leaseExpiry l) ∗ Clock.readAU clockMinReading Q }}
    (App (Val (l @!! go.GoType.PointerType Lease.ty @!! go!"refresh")) (Val #d))
  {{ RET #(); lsF go!"remainingTTL" l ↦{dq1} r ∗ lsF go!"ttl" l ↦{dq2} t ∗
      ∃ (e' : _root_.Perennial.time.Time) (a : Clock.ClockAnchor),
        lsF go!"expiry" l ↦{DFrac.own (1 : Qp).half} e' ∗ leaseAnchor (some a) ∗ Q a.τ a.n a.mono ∗
        ⌜e'.hasMono = true →
          e'.ext' = a.mono - a.s + (d + (if 0 < sint.Z r then r else t) * W64 1000000000)⌝ }}

end spec

end EtcdGrove
end Perennial

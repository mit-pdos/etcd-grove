/-
`(*Lease).Demoted` (`server/lease/lease.go`). Lean-first (no Rocq counterpart); #85 (2026-12-04), for
the peer lease handler's time-to-live answer (`leasehttp.leaseHandler.ServeHTTP`).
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
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- `l.Demoted()` (read-locks `l.expiryMu`, compares the expiry with `forever`), on any goroutine,
with the level-0 token of the lease's leveled pool (`levelTok leaseLvl`), with which it borrows a
reader slot of `l.expiryMu` from that pool (at most `2^30 - 1` live threads), as `Remaining`: some
boolean; no claim on it (the expiry changes with `refresh` and `forever`). -/
abbrev lease.Lease.Demoted.spec : Prop :=
  ∀ (γl : GName) (l : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ isLeaseObj γl l ∗
      levelTok leaseLvl ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ }}
    (App (Val (l @!! go.GoType.PointerType Lease.ty @!! go!"Demoted")) (Val #()))
  {{ (b : Bool), RET #b; levelTok leaseLvl }}

end spec

end EtcdGrove
end Perennial

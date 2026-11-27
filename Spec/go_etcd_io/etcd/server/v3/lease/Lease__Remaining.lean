/-
`(*Lease).Remaining` (`server/lease/lease.go`). Lean-first (no Rocq counterpart); the lease-read plan
(`notes/lease-read-plan.md`, 2026-10-31).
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

/-- `l.Remaining()` (read-locks `l.expiryMu`), on any goroutine, with a token of level `k` of one of
the lease's leveled pools of `l.expiryMu`'s reader slots (`leaseExpLvlOk k`: level `leaseLvl`, 0, with
at most `2^30 - 1` live threads; or, etcd-io/etcd#22730, 2026-11-27, level `leaseRvkLvl`, 1, with at
most `2^28`, for a goroutine without a level-0 token, the server's revocation), with which it
borrows a reader slot from that pool: some
duration (the time until the expiry, read off the clock, or `MaxInt64` if the expiry is unset); no
claim on it (it changes with the clock and with `refresh`). (Until 2026-11-27 the level `leaseLvl`
only: `k := leaseLvl` and the left disjunct are that spec.) -/
abbrev lease.Lease.Remaining.spec : Prop :=
  ∀ (γl : GName) (l : Loc) (k : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ isLeaseObj γl l ∗
      levelTok k ∗ ⌜leaseExpLvlOk (GF := GF) k⌝ }}
    (App (Val (l @!! go.GoType.PointerType Lease.ty @!! go!"Remaining")) (Val #()))
  {{ (d : _root_.Perennial.time.Duration), RET #d; levelTok k }}

end spec

end EtcdGrove
end Perennial

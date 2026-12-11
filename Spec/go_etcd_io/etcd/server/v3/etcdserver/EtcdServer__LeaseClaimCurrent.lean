/-
`s.LeaseClaimCurrent(claim)`: `s.leaseClaimLatest.Load()`, then its index if not nil.
(lease timing S5 stage B, #90, 2026-12-06; the fork's `lease_primary.go` at etcd `102a12b5d8`; the
first slice, safety: ledger 2026-12-06 "the fix's lease-primary functions"). Lean-first; vocabulary
`InvLeasePrimary.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvLeasePrimary

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.LeaseClaimCurrent(claim)`**, any goroutine, at the server's claim fields (`srvLeaseClaimInv`). (Lease
timing S5 stage B, the claim tie's ghost, ledger 2026-12-07) With the caller's half of the claim ghost at `cl`
(`h = some cl`: the apply thread's, lent by `dispatch`), a claim other than `0` is answered current iff it is
`cl` (`claimAnsOk`), the half given back; without it (`h = none`: `confirmLeaseClaim`'s) some boolean. -/
abbrev EtcdServer.LeaseClaimCurrent.spec : Prop :=
  ∀ (s : Loc) (γcl : GName) (claim : w64) (h : Option w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvLeaseClaimInv s γcl ∗
      claimHalfOpt γcl h }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"LeaseClaimCurrent")) (Val #claim))
  {{ (b : Bool), RET #b; ⌜claimAnsOk claim b h⌝ ∗ claimHalfOpt γcl h }}

end spec

end EtcdGrove
end Perennial

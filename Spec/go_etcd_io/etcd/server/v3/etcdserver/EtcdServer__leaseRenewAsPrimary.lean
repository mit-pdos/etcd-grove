/-
`s.leaseRenewAsPrimary(ctx, id)`: the lessor's `Renew` (after a fresh read if not found), acknowledged
only within the window (`waitLeaseAckWindow`).
(lease timing S5 stage B, #90, 2026-12-06; the fork's `lease_primary.go` at etcd `102a12b5d8`; the
first slice, safety: ledger 2026-12-06 "the fix's lease-primary functions"). Lean-first; vocabulary
`InvLeasePrimary.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseCheck
public import Proof.go_etcd_io.etcd.server.v3.lease.RdPoolB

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

/-- **`s.leaseRenewAsPrimary(ctx, id)`** (`LeaseRenew` on the leader, the lease handler's `renew`), any
goroutine, at the reader's view of the server, the configuration's tick fields, the server's lessor of
`γl` with its reader handle (`lessorRdPoolB`: the pool and its bound) and level token (`Renew`'s), the caller's context and a reader slot of the read
loop's lock: a TTL and an error, the resources given back; the error `nil`, the lessor's `ErrNotPrimary`
or its `ErrLeaseNotFound` (`lessor.Renew`'s errors: what `LeaseRenew` and the handler classify). -/
abbrev EtcdServer.leaseRenewAsPrimary.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γl : GName) (et tm : w64) (w : Bool)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (id : w64) (au : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ isServerReadM au s E γr ∗ srvCfgFieldAddr s go!"ElectionTicks" ↦□ et ∗ srvCfgFieldAddr s go!"TickMs" ↦□ tm ∗ srvLessorRd s γl ∗ lease.lessorRdPoolB γl ∗ levelTok lease.lessorLvl ∗
      leaseCtx w ctx cd ∗ srvReadReader s γr }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"leaseRenewAsPrimary")) (Val #(GoInterface.ok ctx))) (Val #id))
  {{ (ttl : w64) (err : GoInterface), RET (PairV #ttl #err); leaseCtx w ctx cd ∗ srvReadReader s γr ∗
      levelTok lease.lessorLvl ∗
      (⌜err = GoInterface.nil⌝ ∨
      (∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.server.v3.lease.ErrNotPrimary ↦□ GoInterface.ok e ∗
        ⌜err = GoInterface.ok e⌝) ∨
      (∃ e : GoInterfaceOk, globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□ GoInterface.ok e ∗
        ⌜err = GoInterface.ok e⌝)) }}

end spec

end EtcdGrove
end Perennial

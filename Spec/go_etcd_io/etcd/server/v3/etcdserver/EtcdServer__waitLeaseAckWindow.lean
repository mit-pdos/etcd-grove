/-
`s.waitLeaseAckWindow(ctx, claim)`: `nil` once a confirmation of `claim` is at most `δ` old, waiting on
newer confirmations, `ctx`, a `ReqTimeout` timer and `s.stopping`.
(lease timing S5 stage B, #90, 2026-12-06; the fork's `lease_primary.go` at etcd `102a12b5d8`; the
first slice, safety: ledger 2026-12-06 "the fix's lease-primary functions"). Lean-first; vocabulary
`InvLeasePrimary.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn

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

/-- **`s.waitLeaseAckWindow(ctx, claim)`**, any goroutine, at the reader's view of the server (the
lease-primary fields, `s.stopping`), the configuration's tick fields (`ReqTimeout`) and the caller's
context: some error, the context given back (its callers map every error to their own; the next slice:
`nil` only within `δ` of a confirmation of `claim`). -/
abbrev EtcdServer.waitLeaseAckWindow.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (et tm : w64) (w : Bool) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (claim : w64) (au : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ isServerReadM au s E γr ∗ srvCfgFieldAddr s go!"ElectionTicks" ↦□ et ∗ srvCfgFieldAddr s go!"TickMs" ↦□ tm ∗ leaseCtx w ctx cd }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"waitLeaseAckWindow")) (Val #(GoInterface.ok ctx))) (Val #claim))
  {{ (err : GoInterface), RET #err; leaseCtx w ctx cd }}

end spec

end EtcdGrove
end Perennial

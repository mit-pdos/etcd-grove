/-
`r.Invoke(ctx, method, args, reply, opts...)` (`client/v3/channel_pool.go`, etcd-io/etcd#21765). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `r.Invoke(ctx, method, args, reply, opts...)` on a `*routingClientConn` over a client whose
pool's default channel is `conn` (`routingAt`), for a context that selects no channel: grpc's
`conn.Invoke` with the same arguments, or, once the client is closed, the pool's closed error (lent
the caller's `levelTok 0` for the read lock, returned in both cases). Stated for any postcondition
`Q` of the call's error. -/
abbrev routingClientConn.Invoke.spec : Prop :=
  ∀ (r conn : Loc) (ctx : GoInterfaceOk) (method : GoString) (args reply : GoInterface)
    (opts : GoSlice) (Q : GoInterface → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ routingAt r conn ∗
      clientv3.noChanKey ctx ∗
      ((levelTok 0 -∗ grpcInvokeWP conn ctx method args reply opts Q) ∧
        (levelTok 0 -∗ ∀ err : GoInterface, poolClosedErr err -∗ Q err)) }}
    (App (App (App (App (App
      (Val (r @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.routingClientConn.ty @!! go!"Invoke"))
      (Val #(GoInterface.ok ctx))) (Val #method)) (Val #args)) (Val #reply)) (Val #opts))
  {{ (err : GoInterface), RET #err; Q err }}

end spec

end EtcdGrove
end Perennial

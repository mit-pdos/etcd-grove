/-
`c.connectionForContext(ctx)` (`client/v3/channel_pool.go`, etcd-io/etcd#21765). Lean-first (no Rocq counterpart).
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

/-- `c.connectionForContext(ctx)` on a client whose pool's default channel is `conn`
(`chanRouteAt`), for a context that selects no channel (`clientv3.noChanKey`): under `epMu`'s read
lock (a reader slot borrowed with the caller's `levelTok 0`), the pool's `"default"` entry, `conn`;
or, once `Close` has set the pool to `nil`, the pool's closed error. -/
abbrev Client.connectionForContext.spec : Prop :=
  ∀ (c conn : Loc) (ctx : GoInterfaceOk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ chanRouteAt c conn ∗
      clientv3.noChanKey ctx }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!! go!"connectionForContext"))
      (Val #(GoInterface.ok ctx)))
  {{ (cc : Loc) (err : GoInterface), RET (PairV #cc #err); levelTok 0 ∗
      ((⌜cc = conn ∧ err = GoInterface.nil⌝) ∨ (⌜cc = null⌝ ∗ poolClosedErr err)) }}

end spec

end EtcdGrove
end Perennial

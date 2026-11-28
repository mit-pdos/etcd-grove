/-
`channelKeyFromContext(ctx)` (`client/v3/channel_key.go`, etcd-io/etcd#21765). Lean-first (no Rocq counterpart).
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

/-- `channelKeyFromContext(ctx)` on a context that selects no channel (`clientv3.noChanKey`: its
`Value(channelKeyContextKey{})` is `nil`): `("", false)`. -/
abbrev channelKeyFromContext.spec : Prop :=
  ∀ (ctx : GoInterfaceOk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ clientv3.noChanKey ctx }}
    (App (Val (@! go_etcd_io.etcd.client.v3.channelKeyFromContext)) (Val #(GoInterface.ok ctx)))
  {{ RET (PairV #(go!"") #false); True }}

end spec

end EtcdGrove
end Perennial

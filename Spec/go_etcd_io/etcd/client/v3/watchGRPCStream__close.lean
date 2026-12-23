/-
`(*clientv3.watchGRPCStream).close()` (`client/v3/watch.go`; (the watch slice's unit W-C). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvWatch

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- `w.close()`: cancels the stream's context, waits for `run` to stop (`donec`), and returns
`ContextError` of the receive error left in `errc`, if any: an error grpc's `status` accepts. (#102 item 12,
2026-12-22) It takes what closing needs (`wgsCloseAt`), no server's facts; until then `isWGS`. -/
abbrev watchGRPCStream.close.spec : Prop :=
  ∀ (G : WgsPrm GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ wgsCloseAt G }}
    (App (Val (G.wgs @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.watchGRPCStream.ty @!! go!"close")) (Val #()))
  {{ (err : GoInterface), RET #err; statusErrOk err }}

end spec

end EtcdGrove
end Perennial

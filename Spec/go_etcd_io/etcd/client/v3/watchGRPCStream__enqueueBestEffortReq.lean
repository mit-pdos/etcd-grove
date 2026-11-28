/-
`(*clientv3.watchGRPCStream).enqueueBestEffortReq(req)` (`client/v3/watch.go`; etcd#21065's send queues, 2026-11-28).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.WatchSend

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

/-- **`w.enqueueBestEffortReq(req)`**: `select`s between sending the cancel or progress request
`req` on `sendBestEffortc`, `donec`/the context being done, and (the queue full) dropping it with a
warning. In the model the request is enqueued in every case, as for `enqueueCreateReq`. -/
abbrev watchGRPCStream.enqueueBestEffortReq.spec : Prop :=
  ∀ (V Vu : WEnv GF) (G : WgsPrm GF) (callSl : GoSlice) (γs : StreamNames) (γq : GName)
    (L : List v3rpc.WatchReqM) (req : Loc) (m : v3rpc.WatchReqM),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isWGS V G callSl ∗
      sendH Vu G γs γq L ∗ v3rpc.watchReqSend req m ∗ ⌜v3rpc.watchReqWireLen m < grpcMsgMax⌝ ∗
      □ watchUpW Vu 0 m }}
    (App (Val (G.wgs @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.watchGRPCStream.ty @!! go!"enqueueBestEffortReq")) (Val #req))
  {{ RET #(); sendH Vu G γs γq (L ++ [m]) ∗ ∃ γe : GName, qAt γq L.length m γe }}

end spec

end EtcdGrove
end Perennial

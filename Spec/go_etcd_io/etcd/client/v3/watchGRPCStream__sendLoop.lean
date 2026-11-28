/-
`(*clientv3.watchGRPCStream).sendLoop(wc)` (`client/v3/watch.go`; etcd#21065's send queues, 2026-11-28).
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

/-- **`w.sendLoop(wc)`** on the client end of a gRPC watch stream: receives the requests of
`sendCreatec` and `sendBestEffortc` (closable bags, `sendMsgP`) and sends each on the stream, its
commit registering, in the send invariant, the enqueue index it came from (`sendInv`); returns
when a queue is closed and drained, a `Send` fails, `donec` is closed or the stream's context is
done, with its halves of the fields (`sendLoopRes`, which its goroutine gives to `sendWg.Done()`). -/
abbrev watchGRPCStream.sendLoop.spec : Prop :=
  ∀ (V Vu : WEnv GF) (G : WgsPrm GF) (callSl : GoSlice) (wc : GoInterface) (γs : StreamNames)
    (Md : GoString → GrpcMd → IProp GF)
    (Dn : GoString → GrpcMd → Nat → v3rpc.WatchRespM → IProp GF)
    (cd' : context.ContextDesc (IProp GF)) (γq : GName) (cc cb : Loc) (γcc γcb : ChanNames)
    (oc ob : GName),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (isWGS V G callSl ∗
      v3rpc.cliWatchStreamIs wc γs (watchUpW Vu) Md Dn cd' ∗ inv sendN (sendInv γs γq) ∗
      isCBag γcc cc (sendMsgP Vu γq) oc ∗ isCBag γcb cb (sendMsgP Vu γq) ob ∗ sendLoopRes G cc cb) }}
    (App (Val (G.wgs @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.watchGRPCStream.ty @!! go!"sendLoop")) (Val #wc))
  {{ RET #(); levelTok 0 ∗ sendLoopRes G cc cb }}

end spec

end EtcdGrove
end Perennial

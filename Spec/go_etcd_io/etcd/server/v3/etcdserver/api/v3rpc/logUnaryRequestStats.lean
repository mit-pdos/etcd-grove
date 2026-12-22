/-
`v3rpc.logUnaryRequestStats` (`v3rpc/interceptor.go`; until 2026-12-22 the trust boundary of unit P3b). Lean-first (no Rocq counterpart); the vocabulary is
`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/InvQuota.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvQuota
public import Spec.go_uber_org.zap.Defs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`logUnaryRequestStats(ctx, lg, warn, info, start, req, resp)` returns** (the log interceptor's
deferred call): it measures the call's duration and, if the logger is at debug level or the call was slower
than `warn`, logs the peer, the method and the request's and response's counts, sizes and contents. What it
reads:
- the logger, a zap logger; the call's `info` (`FullMethod`, read-only);
- `ctx.Value(peerKey{})`, whose `Addr.String()` it calls: the transport's peer (`peer.peerCtxOk`: a typed nil
  `*Peer`, or one with a nil `Addr`, would panic);
- `resp`, if a response of the KV service's `Range`, `Put`, `DeleteRange` or `Txn`: nil or frozen
  (`srvRespShow`), as the handler returns it to grpc, which marshals it after;
- `req`, for such a response: frozen since it was decoded (`learnerReqOk`'s `kvReqLogOk`). It reads both after the
  handler, while the applied request may still be read elsewhere, so a handler that wrote one would race with it.

(2026-12-22) Until then an axiom without the last two premises, which the body needs. -/
abbrev v3rpc.logUnaryRequestStats.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (lg : Loc) (warn : w64) (info : Loc) (start : time.Time)
    (req resp : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      zapLoggerOk lg ∗ srvInfoIs info ∗ peer.peerCtxOk ctx ∗ v3rpc.learnerReqOk req ∗ srvRespShow resp }}
    (App (App (App (App (App (App (App (Val (@! v3rpc.logUnaryRequestStats))
      (Val #(GoInterface.ok ctx)))
      (Val #lg)) (Val #warn)) (Val #info)) (Val #start)) (Val #req)) (Val #resp))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial

/-
`v3rpc.logUnaryRequestStats` (`v3rpc/interceptor.go`; with its body since 2026-12-28, until then the trust boundary of unit
P3b). Lean-first (no Rocq counterpart); the vocabulary is
`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/InvQuota.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvQuota
public import Spec.go_uber_org.zap.Defs
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LogResp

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

/-- **`logUnaryRequestStats(ctx, lg, warn, info, start, req, resp)` returns** (the log
interceptor's deferred call): with a non-nil logger (`lg.Core().Enabled`, `lg.Debug`/`Warn`) and
the call's `info` (`FullMethod`, read-only), it measures the call's duration, and if the logger
is at debug level or the call was slow, logs the peer (`peer.FromContext`), the method and the
request's and response's sizes and contents (`proto.Size`, the messages' stringers). It reads
`req` and `resp` (a decoded request, the response the handler returned, as `any`) only if they are
one of the four KV messages its type switch names, and those must be frozen and well formed
(`EtcdPb.reqLogOk`, `respLogOk`; 2026-12-28: until then any `req` and `resp`, which is false of Go:
malformed unknown fields panic in `prototext`, a nil operation in the transaction stringer,
`nonissues/etcd-log-unary-stats-malformed-message.md`).
(premise-fixes-7) `peer.FromContext(ctx)` reads `ctx.Value(peerKey{})`, and the log calls
`peerInfo.Addr.String()`: the context is not nil and its peer is the transport's
(`peer.peerCtxOk`: a typed nil `*Peer`, or one with a nil `Addr`, would panic). -/
abbrev v3rpc.logUnaryRequestStats.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (lg : Loc) (warn : w64) (info : Loc) (start : time.Time)
    (req resp : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      zapLoggerOk lg ∗ srvInfoIs info ∗ peer.peerCtxOk ctx ∗
      EtcdPb.reqLogOk req ∗ EtcdPb.respLogOk resp }}
    (App (App (App (App (App (App (App (Val (@! v3rpc.logUnaryRequestStats))
      (Val #(GoInterface.ok ctx)))
      (Val #lg)) (Val #warn)) (Val #info)) (Val #start)) (Val #req)) (Val #resp))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial

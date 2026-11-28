/-
`v3rpc.quotaLeaseServer.LeaseGrant` (`v3rpc/quota.go`; the client lease's stage (c)). Lean-first
(no Rocq counterpart); the vocabulary is
`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/InvLease.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvLease

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.UnaryHandlerT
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

/-- **`q.LeaseGrant(ctx, r)`** on a `*quotaLeaseServer` over a service `ls` whose `LeaseGrant`
meets `Spec` with the resource `S` (`grpcHandlerOwnOk`: it may write the decoded request, whose
owned part `Req.recvOwn` it is handed; the lease-grant plan, 2026-11-02), for the server `s`: the quota check, then
`ls.LeaseGrant(ctx, r)`: `S` and the check's reader slots (`quotaRd`; per-type stage B3: the inner call takes the check's `lgMu` reader with `S`, in turn) come back, and on success the
response is `ls.LeaseGrant`'s (at some `m'` with `Φ m'`); as `quotaKVServer.Put`. (Auth-lease S3c,
Draft §7.4, 2026-11-15: metadata-indexed, as `quotaKVServer.Put.spec`, with its error clause: the
spec `Spec` at the run's incoming metadata, `grpcHandlerOwnOkMd`; the plain form is its instance at
`GrpcSpec.md`, `quotaLease_grantHandlerOk_of`.) -/
abbrev v3rpc.quotaLeaseServer.LeaseGrant.spec : Prop :=
  ∀ (Req Rep : ProtoMsg GF) (Spec : GrpcSpecMd Req Rep) (q s : Loc) (ls : GoInterfaceOk)
    (S : IProp GF) (T : GoInterfaceOk → IProp GF) (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (r : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      v3rpc.quotaLeaseServerAt q ls s ∗
      grpcHandlerOwnOkMdT #(methods ls.ty go!"LeaseGrant" ls.v) iprop(S ∗ srvLgReader s) Spec T ∗
      S ∗ v3rpc.quotaRd s ∗
      context.isContext ci cd ∗ grpcRunCtxW ci ∗ T ci ∗ Req.recv r m ∗ Req.recvOwn r m ∗
      grpcSpecAt Spec ci m Φ Ψe }}
    (App (App (Val (q @!! go.GoType.PointerType v3rpc.quotaLeaseServer.ty @!! go!"LeaseGrant"))
      (Val #(GoInterface.ok ci))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); S ∗ v3rpc.quotaRd s ∗
      (⌜err = GoInterface.nil⌝ -∗ ∃ m' : Rep.M, Rep.send resp m' ∗ Φ m') ∗
      ⌜err ≠ GoInterface.nil → resp = null⌝ ∗ handlerErrOut Ψe err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err }}

end spec

end EtcdGrove
end Perennial

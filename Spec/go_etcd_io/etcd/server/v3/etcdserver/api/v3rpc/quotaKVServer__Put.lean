/-
`v3rpc.quotaKVServer.Put` (`v3rpc/quota.go`; unit P3b). Lean-first (no Rocq counterpart); the
vocabulary is `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/InvQuota.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvQuota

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

/-- **`q.Put(ctx, r)`** on a `*quotaKVServer` over a service `kv` whose `Put` meets `Spec` with
the resource `S` (`grpcHandlerOkMd`: at the run's metadata, E3zb), for the server `s`: the quota check (over the current
backend, `quotaAlarmer.check`), then `kv.Put(ctx, r)`: `S` and the check's reader slots
(`quotaRd`: of `lgMu` and `bemu`; per-type stage B3: the inner call takes the check's `lgMu` reader with `S`, in turn; until D22g (A) the alarm's request-path view, id budget,
`leadTimeMu` slot and `E.RD`) come back, and on success the response is `kv.Put`'s (at some `m'`
with `Φ m'`). -/
abbrev v3rpc.quotaKVServer.Put.spec : Prop :=
  ∀ (Req Rep : ProtoMsg GF) (Spec : GrpcSpecMd Req Rep) (q s : Loc) (kv : GoInterfaceOk)
    (S : IProp GF) (T : GoInterfaceOk → IProp GF) (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (r : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      v3rpc.quotaKVServerAt q kv s ∗ grpcHandlerOkMdT #(methods kv.ty go!"Put" kv.v) iprop(S ∗ srvLgReader s) Spec T ∗
      S ∗ v3rpc.quotaRd s ∗
      context.isContext ci cd ∗ grpcRunCtxW ci ∗ T ci ∗ Req.recv r m ∗
      apply.quotaReqOk (go.GoType.PointerType etcdserverpb.PutRequest.ty) r ∗ grpcSpecAt Spec ci m Φ Ψe }}
    (App (App (Val (q @!! go.GoType.PointerType v3rpc.quotaKVServer.ty @!! go!"Put"))
      (Val #(GoInterface.ok ci))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); S ∗ v3rpc.quotaRd s ∗
      (⌜err = GoInterface.nil⌝ -∗ ∃ m' : Rep.M, Rep.send resp m' ∗ Φ m') ∗
      ⌜err ≠ GoInterface.nil → resp = null⌝ ∗ handlerErrOut Ψe err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err }}

end spec

end EtcdGrove
end Perennial

/-
`(*clientv3.retryKVClient).Range(ctx, in, opts...)` (`client/v3/retry.go`, translated for unit C1, the client meets the server). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.client.v3.KVRequestCodec
public import Proof.go_etcd_io.etcd.client.v3.Forward.Outcome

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

/-- `rkv.Range(ctx, in, opts...)` on a `*retryKVClient` over a stub on a connection to `addr`:
`rkv.kc.Range(ctx, in, append(opts, withRepeatablePolicy())...)` (the options' slice full,
`len = cap`: the `append` reallocates): the call's answer (`rangeCallOutFor fwd`), at an error the caller's
error outcome (`ifcErrOutA`, whose direct part since 2026-12-22; k8s 7e-1). -/
abbrev retryKVClient.Range.specWith
    (post : (RangeRespM → IProp GF) → Loc → GoInterface → IProp GF) : Prop :=
  ∀ (rkv conn : Loc) (addr : List GoString) (Spec : GrpcSpecMd (GF := GF) pbRangeRequestU pbRangeResponse)
    (Q : RangeRespM → IProp GF) (ctx : GoInterfaceOk) (om : GrpcMd) (cd : context.ContextDesc (IProp GF))
    (inp : Loc) (req : etcdserverpb.RangeRequest) (k e : GoString) (opts : GoSlice)
    (vs : List GoInterface) (Ψe : GoString → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (retryKVAt rkv conn ∗
      isEtcdConn conn addr ∗ isGrpcRpcsMd addr go!"/etcdserverpb.KV/Range" Spec ∗
      metadata.outMD ctx om ∗ □ ▷ attemptPre conn om Spec (rangeReqOp req k e) Q Ψe ∗ ctxOk ctx cd ∗ inp ↦ req ∗ req.Key' ↦*□ k ∗ req.RangeEnd' ↦*□ e ∗
      opts ↦*□ vs ∗ ⌜opts.len = opts.cap⌝ ∗ callOptsOk vs ∗
      ⌜req.unknownFields' = slice.nil ∧ (pbRangeRequestU (GF := GF)).wireLen (rangeReqOp req k e) < grpcMsgMax⌝) }}
    (App (App (App (Val (rkv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.retryKVClient.ty @!!
        go!"Range")) (Val #(GoInterface.ok ctx))) (Val #inp)) (Val #opts))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((∃ req' : etcdserverpb.RangeRequest, inp ↦ req') ∗ post Q resp err ∗
      (⌜err ≠ GoInterface.nil⌝ -∗ ifcErrOutA go!"/etcdserverpb.KV/Range" addr Ψe err)) }}

abbrev retryKVClient.Range.specFor (fwd : Bool) : Prop := retryKVClient.Range.specWith (GF := GF) (rangeCallOutFor fwd)

abbrev retryKVClient.Range.spec : Prop := retryKVClient.Range.specWith (GF := GF) rangeCallOut

end spec

end EtcdGrove
end Perennial

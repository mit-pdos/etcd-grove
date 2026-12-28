/-
`(*clientv3.retryKVClient).Put(ctx, in, opts...)` (`client/v3/retry.go`, translated for unit C1, the client meets the server). Lean-first (no Rocq counterpart).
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

/-- `rkv.Put(ctx, in, opts...)` on a `*retryKVClient` over a stub on a connection to `addr`:
`rkv.kc.Put(ctx, in, opts...)`: the call's answer (`putCallOutFor fwd`), at an error the caller's error outcome
(`ifcErrOutA`, whose direct part since 2026-12-22; kvscw, #84, 2026-12-06). -/
abbrev retryKVClient.Put.specWith
    (post : (PutRespM → IProp GF) → Loc → GoInterface → IProp GF) : Prop :=
  ∀ (rkv conn : Loc) (addr : List GoString) (Spec : GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse)
    (Q : PutRespM → IProp GF) (ctx : GoInterfaceOk) (om : GrpcMd) (cd : context.ContextDesc (IProp GF))
    (inp : Loc) (req : etcdserverpb.PutRequest) (k v : GoString) (opts : GoSlice)
    (vs : List GoInterface) (Ψe : GoString → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (retryKVAt rkv conn ∗
      isEtcdConn conn addr ∗ isGrpcRpcsMd addr go!"/etcdserverpb.KV/Put" Spec ∗
      metadata.outMD ctx om ∗ reqPre conn go!"/etcdserverpb.KV/Put" addr vs (attemptPre conn om Spec (putReqOp req k v) Q Ψe) ∗ ctxOk ctx cd ∗ inp ↦ req ∗ req.Key' ↦*□ k ∗ req.Value' ↦*□ v ∗
      opts ↦*□ vs ∗ callOptsOk vs ∗
      ⌜req.unknownFields' = slice.nil ∧ (pbPutRequestU (GF := GF)).wireLen (putReqOp req k v) < grpcMsgMax⌝) }}
    (App (App (App (Val (rkv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.retryKVClient.ty @!!
        go!"Put")) (Val #(GoInterface.ok ctx))) (Val #inp)) (Val #opts))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((∃ req' : etcdserverpb.PutRequest, inp ↦ req') ∗ post Q resp err ∗
      (⌜err ≠ GoInterface.nil⌝ -∗ ifcErrOutA go!"/etcdserverpb.KV/Put" addr Ψe err)) }}

abbrev retryKVClient.Put.specFor (fwd : Bool) : Prop := retryKVClient.Put.specWith (GF := GF) (putCallOutFor fwd)

abbrev retryKVClient.Put.spec : Prop := retryKVClient.Put.specWith (GF := GF) putCallOut

end spec

end EtcdGrove
end Perennial

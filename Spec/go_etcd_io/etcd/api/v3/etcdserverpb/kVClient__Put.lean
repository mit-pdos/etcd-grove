/-
`(*etcdserverpb.kVClient).Put(ctx, in, opts...)` (`api/etcdserverpb/rpc_grpc.pb.go`, the generated
KV stub; translated for unit C1, the client meets the server). Lean-first (no Rocq counterpart).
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

/-- `c.Put(ctx, in, opts...)` on a stub on a connection to the server at `addr` (`kvStubAt`),
for a metadata-indexed spec `Spec` the server registered for the method (since 2026-10-28, the auth
plan's E3zc; a plain one is `GrpcSpec.md`) and the caller's `Φ` at every metadata an attempt may
deliver (`attemptPre`): `Invoke` of
`"/etcdserverpb.KV/Put"` with `grpc.StaticMethod()` before the options, into a new
`*PutResponse`: the call's answer (`putCallOutFor fwd`, the run's `Φ`), at an error the caller's error
outcome `Ψe` (`ifcErrOutA`, whose direct part since 2026-12-22; as `kVClient.Range`'s since kvscw, #84, 2026-12-06); the request comes back. The
request has no unknown fields (a struct literal) and its encoding is below `grpcMsgMax` (2026-10-30:
grpc marshals before it checks a size, `grpcInvokerOk`). -/
abbrev kVClient.Put.specWith
    (post : (PutRespM → IProp GF) → Loc → GoInterface → IProp GF) : Prop :=
  ∀ (kc conn : Loc) (addr : List GoString) (Spec : GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse)
    (Φ : PutRespM → IProp GF) (ctx : GoInterfaceOk) (om : GrpcMd) (cd : context.ContextDesc (IProp GF))
    (inp : Loc) (req : etcdserverpb.PutRequest) (k v : GoString) (opts : GoSlice)
    (vs : List GoInterface) (Ψe : GoString → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗ (kvStubAt kc conn ∗
      isEtcdConn conn addr ∗ isGrpcRpcsMd addr go!"/etcdserverpb.KV/Put" Spec ∗
      metadata.outMD ctx om ∗ reqPre conn go!"/etcdserverpb.KV/Put" addr vs (attemptPre conn om Spec (putReqOp req k v) Φ Ψe) ∗ ctxOk ctx cd ∗ inp ↦ req ∗ req.Key' ↦*□ k ∗ req.Value' ↦*□ v ∗
      opts ↦*□ vs ∗ callOptsOk vs ∗
      ⌜req.unknownFields' = slice.nil ∧ (pbPutRequestU (GF := GF)).wireLen (putReqOp req k v) < grpcMsgMax⌝) }}
    (App (App (App (Val (kc @!! go.GoType.PointerType etcdserverpb.kVClient.ty @!! go!"Put"))
      (Val #(GoInterface.ok ctx))) (Val #inp)) (Val #opts))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((∃ req' : etcdserverpb.PutRequest, inp ↦ req') ∗ post Φ resp err ∗
      (⌜err ≠ GoInterface.nil⌝ -∗ ifcErrOutA go!"/etcdserverpb.KV/Put" addr Ψe err)) }}

abbrev kVClient.Put.specFor (fwd : Bool) : Prop := kVClient.Put.specWith (GF := GF) (putCallOutFor fwd)

abbrev kVClient.Put.spec : Prop := kVClient.Put.specWith (GF := GF) putCallOut

end spec

end EtcdGrove
end Perennial

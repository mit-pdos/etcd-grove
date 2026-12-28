/-
`(*etcdserverpb.kVClient).Put(ctx, in, opts...)` (`api/etcdserverpb/rpc_grpc.pb.go`, the generated
KV stub; translated for unit C1, the client meets the server). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.client.v3.TxnFrozen
public import Proof.go_etcd_io.etcd.client.v3.TxnModelDepth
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

/-- `c.Txn(ctx, in, opts...)` on a stub on a connection to the server at `addr` (`kvStubAt`),
for a metadata-indexed spec `Spec` the server registered for the method (since 2026-10-28, the auth
plan's E3zc; a plain one is `GrpcSpec.md`) and the caller's `Φ` at every metadata an attempt may
deliver (`attemptPre`): `Invoke` of
`"/etcdserverpb.KV/Txn"` with `grpc.StaticMethod()` before the options, into a new
`*TxnResponse`: the call's answer (`txnCallOutFor fwd`, the run's `Φ`), at an error the caller's error
outcome `Ψe` (`ifcErrOut`; as `kVClient.Range`'s since kvscw, #84, 2026-12-06); the request comes back. The
request has no unknown fields (a struct literal) and its encoding is below `grpcMsgMax` (2026-10-30:
grpc marshals before it checks a size, `grpcInvokerOk`), and the transaction is nested within protobuf-go's
recursion limit (`txnModelDepth t ≤ pbRecursionLimit`; 2026-12-05, #81's option (1): the restated `TxnRequest`
model's send carries `marshals`, whose depth part Go's `Marshal` does not check, so the caller proves it; the
client's plain transactions are nested three levels). -/
abbrev kVClient.Txn.specWith
    (post : (TxnRespM → IProp GF) → Loc → GoInterface → IProp GF) : Prop :=
  ∀ (kc conn : Loc) (addr : List GoString) (Spec : GrpcSpecMd (GF := GF) pbTxnRequestU pbTxnResponse)
    (Φ : TxnRespM → IProp GF) (ctx : GoInterfaceOk) (om : GrpcMd) (cd : context.ContextDesc (IProp GF))
    (inp : Loc) (req : etcdserverpb.TxnRequest) (t : TxnModel) (opts : GoSlice)
    (vs : List GoInterface) (Ψe : GoString → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗ (kvStubAt kc conn ∗
      isEtcdConn conn addr ∗ isGrpcRpcsMd addr go!"/etcdserverpb.KV/Txn" Spec ∗
      metadata.outMD ctx om ∗ reqPre conn go!"/etcdserverpb.KV/Txn" addr vs (attemptPre conn om Spec t Φ Ψe) ∗ ctxOk ctx cd ∗ inp ↦ req ∗ txnReqFrozenAt req t ∗
      opts ↦*□ vs ∗ callOptsOk vs ∗
      ⌜req.unknownFields' = slice.nil ∧ (pbTxnRequestU (GF := GF)).wireLen t < grpcMsgMax ∧
        txnModelDepth t ≤ EtcdPb.pbRecursionLimit⌝) }}
    (App (App (App (Val (kc @!! go.GoType.PointerType etcdserverpb.kVClient.ty @!! go!"Txn"))
      (Val #(GoInterface.ok ctx))) (Val #inp)) (Val #opts))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((∃ req' : etcdserverpb.TxnRequest, inp ↦ req') ∗ post Φ resp err ∗
      (⌜err ≠ GoInterface.nil⌝ -∗ ifcErrOut go!"/etcdserverpb.KV/Txn" addr Ψe err)) }}

abbrev kVClient.Txn.specFor (fwd : Bool) : Prop := kVClient.Txn.specWith (GF := GF) (txnCallOutFor fwd)

abbrev kVClient.Txn.spec : Prop := kVClient.Txn.specWith (GF := GF) txnCallOut

end spec

end EtcdGrove
end Perennial

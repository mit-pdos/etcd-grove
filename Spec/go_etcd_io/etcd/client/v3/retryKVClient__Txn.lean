/-
`(*clientv3.retryKVClient).Put(ctx, in, opts...)` (`client/v3/retry.go`, translated for unit C1, the client meets the server). Lean-first (no Rocq counterpart).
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

/-- `rkv.Txn(ctx, in, opts...)` on a `*retryKVClient` over a stub on a connection to `addr`:
`rkv.kc.Txn(ctx, in, opts...)`: the call's answer (`txnCallOutFor fwd`), at an error the caller's error outcome
(`ifcErrOut`; kvscw, #84, 2026-12-06). The request's premises are the stub's
(`kVClient.Txn.spec`): no unknown fields, its encoding below `grpcMsgMax`, the transaction nested within
protobuf-go's recursion limit (2026-12-05, #81's option (1)). -/
abbrev retryKVClient.Txn.specWith
    (post : (TxnRespM → IProp GF) → Loc → GoInterface → IProp GF) : Prop :=
  ∀ (rkv conn : Loc) (addr : List GoString) (Spec : GrpcSpecMd (GF := GF) pbTxnRequestU pbTxnResponse)
    (Q : TxnRespM → IProp GF) (ctx : GoInterfaceOk) (om : GrpcMd) (cd : context.ContextDesc (IProp GF))
    (inp : Loc) (req : etcdserverpb.TxnRequest) (t : TxnModel) (opts : GoSlice)
    (vs : List GoInterface) (Ψe : GoString → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (retryKVAt rkv conn ∗
      isEtcdConn conn addr ∗ isGrpcRpcsMd addr go!"/etcdserverpb.KV/Txn" Spec ∗
      metadata.outMD ctx om ∗ reqPre conn go!"/etcdserverpb.KV/Txn" addr vs (attemptPre conn om Spec t Q Ψe) ∗ ctxOk ctx cd ∗ inp ↦ req ∗ txnReqFrozenAt req t ∗
      opts ↦*□ vs ∗ callOptsOk vs ∗
      ⌜req.unknownFields' = slice.nil ∧ (pbTxnRequestU (GF := GF)).wireLen t < grpcMsgMax ∧
        txnModelDepth t ≤ EtcdPb.pbRecursionLimit⌝) }}
    (App (App (App (Val (rkv @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.retryKVClient.ty @!!
        go!"Txn")) (Val #(GoInterface.ok ctx))) (Val #inp)) (Val #opts))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((∃ req' : etcdserverpb.TxnRequest, inp ↦ req') ∗ post Q resp err ∗
      (⌜err ≠ GoInterface.nil⌝ -∗ ifcErrOut go!"/etcdserverpb.KV/Txn" addr Ψe err)) }}

abbrev retryKVClient.Txn.specFor (fwd : Bool) : Prop := retryKVClient.Txn.specWith (GF := GF) (txnCallOutFor fwd)

abbrev retryKVClient.Txn.spec : Prop := retryKVClient.Txn.specWith (GF := GF) txnCallOut

end spec

end EtcdGrove
end Perennial

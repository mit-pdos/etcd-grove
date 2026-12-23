/-
**`TxnRequest`'s grpc request model, restated over its instance, is protobuf's codec** (#81 K-a2, step S6,
2026-12-04): the bridge of `TxnReqCodec.lean` with the instance's linked contracts
(`etcdserverpb/PbTxnRequestCodecOkLinked.lean`) and the instance's freeze law (#37's `txnReqDecC_freeze`),
closed. The proxy also uses the resulting round trip on client encodings.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.TxnReqCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeTxn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

/-- A valid client request below the transport limit fits the decoder's
length bound. The proxy needs the entire decoded record, including fields
omitted from the transaction model. -/
theorem txnReqDecodeC_of_wire (c : TxnReqC) (hu : txnReqUfNil c) (hok : txnReqOkM c)
    (hw : txnWireLen (txnReqToM c) < grpcMsgMax) (hd : txnReqDepth c ≤ pbRecursionLimit) :
    txnReqDecodeC (txnReqEnc c) = some c := by
  have hs := txnReqSize_le_wire c hu hok hw
  exact txnReqDecodeC_enc c (txnReqUfOk_of_nil hu)
    (Nat.lt_trans (Nat.lt_of_le_of_lt hs hw) (by decide)) hd

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [pb_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

/-- **`pbTxnRequest`, restated, is protobuf's codec** (closed). -/
theorem pbTxnRequestU_codecOkE :
    (pbTxnRequestU (GF := GF)).CodecOkE txnReqEncU :=
  ProtoMsg.codecOkE_of pbTxnReqC_codecOk_linked pbTxnReqC_ownedOk_linked
    (pbTxnRequestU_codecAt (fun l c => txnReqDecC_freeze l c ⊤))

end linked

-- the axioms of the check: Lean's only
#print axioms pbTxnRequestU_codecOkE

end EtcdGrove
end Perennial

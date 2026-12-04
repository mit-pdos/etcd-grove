/-
**`TxnRequest`'s grpc request model, restated over its instance, is protobuf's codec** (#81 K-a2, step S6,
2026-12-04): the bridge of `TxnReqCodec.lean` with the instance's linked contracts
(`etcdserverpb/PbTxnRequestCodecOkLinked.lean`), closed but for the instance's freeze law (#37's). A linking
module; nothing imports it.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.TxnReqCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestCodecOkLinked

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [pb_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

/-- **`pbTxnRequest`, restated, is protobuf's codec** (given the instance's freeze law). -/
theorem pbTxnRequestU_codecOkE (hfz : txnReqFreezeLaw (GF := GF)) :
    (pbTxnRequestU (GF := GF)).CodecOkE txnReqEncU :=
  ProtoMsg.codecOkE_of pbTxnReqC_codecOk_linked pbTxnReqC_ownedOk_linked (pbTxnRequestU_codecAt hfz)

end linked

-- the axioms of the check: Lean's only
#print axioms pbTxnRequestU_codecOkE

end EtcdGrove
end Perennial

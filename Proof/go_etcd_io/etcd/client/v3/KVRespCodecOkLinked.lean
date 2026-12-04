/-
**The KV service's frozen replies, restated over their instances, are protobuf's codec, closed** (#81 K-a2,
S6 preparation, 2026-12-04): `pbXResponseU_codecAt` (`KVRespCodec.lean`) with the instances' linked contracts
(`PbPutResponseCodecOkLinked.lean`, ...) and their freeze laws (#37's `etcdserverpb/PbOwnFreeze.lean`). A linking module; nothing
imports it.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KVRespCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreeze
public import Proof.go_etcd_io.etcd.client.v3.RangeRespCodec
public import Proof.go_etcd_io.etcd.client.v3.TxnRespCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponseCodecOkLinked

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
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]


/-- **`pbPutResponse`, restated, is protobuf's codec** (closed: the instance's freeze law is #37's `PbOwnFreeze`). -/
theorem pbPutResponseU_codecOkE :
    (pbPutResponseU (GF := GF)).CodecOkE putRespRepEnc :=
  ProtoMsg.codecOkE_of pbPutRespC_codecOk_linked pbPutRespC_ownedOk_linked (pbPutResponseU_codecAt (fun l c => putRespOwnC_freeze l c ⊤))

/-- **`pbDeleteRangeResponse`, restated, is protobuf's codec** (closed: the instance's freeze law is #37's `PbOwnFreeze`). -/
theorem pbDeleteRangeResponseU_codecOkE :
    (pbDeleteRangeResponseU (GF := GF)).CodecOkE delRespRepEnc :=
  ProtoMsg.codecOkE_of pbDelRangeRespC_codecOk_linked pbDelRangeRespC_ownedOk_linked (pbDeleteRangeResponseU_codecAt (fun l c => delRangeRespOwnC_freeze l c ⊤))

/-- **`pbCompactionResponse`, restated, is protobuf's codec** (closed: the instance's freeze law is #37's `PbOwnFreeze`). -/
theorem pbCompactionResponseU_codecOkE :
    (pbCompactionResponseU (GF := GF)).CodecOkE compactRespRepEnc :=
  ProtoMsg.codecOkE_of pbCompactRespC_codecOk_linked pbCompactRespC_ownedOk_linked (pbCompactionResponseU_codecAt (fun l c => compactRespOwnC_freeze l c ⊤))

/-- **`pbRangeResponse`, restated, is protobuf's codec** (closed: its received message is owned). -/
theorem pbRangeResponseU_codecOkE : (pbRangeResponseU (GF := GF)).CodecOkE rangeRespRepEnc :=
  ProtoMsg.codecOkE_of pbRangeRespC_codecOk_linked pbRangeRespC_ownedOk_linked pbRangeResponseU_codecAt

/-- **`pbTxnResponse`, restated, is protobuf's codec** (closed: the instance's freeze law is #37's). -/
theorem pbTxnResponseU_codecOkE [go_etcd_io.etcd.client.v3.Assumptions] :
    (pbTxnResponseU (GF := GF)).CodecOkE txnRespRepEnc :=
  ProtoMsg.codecOkE_of pbTxnRespC_codecOk_linked pbTxnRespC_ownedOk_linked pbTxnResponseU_codecAt

end linked

-- the axioms of the checks: Lean's only
#print axioms pbPutResponseU_codecOkE
#print axioms pbDeleteRangeResponseU_codecOkE
#print axioms pbCompactionResponseU_codecOkE
#print axioms pbRangeResponseU_codecOkE
#print axioms pbTxnResponseU_codecOkE

end EtcdGrove
end Perennial

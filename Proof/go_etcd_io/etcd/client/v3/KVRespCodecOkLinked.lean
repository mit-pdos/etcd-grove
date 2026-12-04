/-
**The KV service's frozen replies, restated over their instances, are protobuf's codec, closed but for the
instances' freeze laws** (#81 K-a2, S6 preparation, 2026-12-04): `pbXResponseU_codecAt` (`KVRespCodec.lean`)
with the instances' linked contracts (`PbPutResponseCodecOkLinked.lean`, ...). A linking module; nothing
imports it.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KVRespCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionResponseCodecOkLinked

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


/-- **`pbPutResponse`, restated, is protobuf's codec** (given the instance's freeze law, #37's, to come). -/
theorem pbPutResponseU_codecOkE (hfz : putRespFreezeLaw (GF := GF)) :
    (pbPutResponseU (GF := GF)).CodecOkE putRespRepEnc :=
  ProtoMsg.codecOkE_of pbPutRespC_codecOk_linked pbPutRespC_ownedOk_linked (pbPutResponseU_codecAt hfz)

/-- **`pbDeleteRangeResponse`, restated, is protobuf's codec** (given the instance's freeze law, #37's, to come). -/
theorem pbDeleteRangeResponseU_codecOkE (hfz : delRangeRespFreezeLaw (GF := GF)) :
    (pbDeleteRangeResponseU (GF := GF)).CodecOkE delRespRepEnc :=
  ProtoMsg.codecOkE_of pbDelRangeRespC_codecOk_linked pbDelRangeRespC_ownedOk_linked (pbDeleteRangeResponseU_codecAt hfz)

/-- **`pbCompactionResponse`, restated, is protobuf's codec** (given the instance's freeze law, #37's, to come). -/
theorem pbCompactionResponseU_codecOkE (hfz : compactRespFreezeLaw (GF := GF)) :
    (pbCompactionResponseU (GF := GF)).CodecOkE compactRespRepEnc :=
  ProtoMsg.codecOkE_of pbCompactRespC_codecOk_linked pbCompactRespC_ownedOk_linked (pbCompactionResponseU_codecAt hfz)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbPutResponseU_codecOkE
#print axioms pbDeleteRangeResponseU_codecOkE
#print axioms pbCompactionResponseU_codecOkE

end EtcdGrove
end Perennial

/-
**`Put`'s request and reply models are protobuf's codec** (K-a2, 2026-12-28): what grpc's contracts ask of a
message model (`grpcReqOk`, `grpcRepOk`), proved from the types' `PbModel*` methods (`PbCodecOk`, `PbOwnedOk`,
`PbMarshalFailOk`) and the models' bridges to them (`pbPutRequestU_codecAt`, `pbPutResponse_codecAt`). Until
then the axioms `pbPutRequestT_reg` and `pbPutResponseT_reg`. A linking module.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.GrpcTys
public import Proof.go_etcd_io.etcd.client.v3.KVRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.client.v3.KVRespCodecOkLinked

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

/-- **grpc may use `pbPutRequestT` for a `PutRequest`**: it is protobuf's codec. -/
theorem pbPutRequestT_ok : grpcReqOk (pbPutRequestT (GF := GF)) :=
  .of_exact pbPutReqC pbPutReqO (pbgen_etcdserverpb_PutRequest go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest.ty.eq_1) pbPutRequestT_reqSat.1
    pbPutReqC_codecOk_linked pbPutReqC_ownedOk_linked pbPutReqC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE (pbPutRequestU_codecAt (fun l c => putReqOwnC_freeze l c ⊤)))

/-- **grpc may use `pbPutResponseT` for a `PutResponse`**: it is protobuf's codec. -/
theorem pbPutResponseT_ok : grpcRepOk (pbPutResponseT (GF := GF)) :=
  .of_exact pbPutRespC pbPutRespO (pbgen_etcdserverpb_PutResponse go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse.ty.eq_1) pbPutResponseT_repSat.1
    pbPutRespC_codecOk_linked pbPutRespC_ownedOk_linked pbPutRespC_exactOk_linked
    (ProtoMsg.codecAtW_of_codecAtE pbPutResponse_codecAt)

/-- `Put`'s entry of etcd's table. -/
@[simp] theorem etcdTys_put :
    etcdTys (GF := GF) go!"/etcdserverpb.KV/Put" = some (pbPutRequestT, pbPutResponseT) :=
  etcdTys_put_of pbPutRequestT_ok pbPutResponseT_ok

end linked

-- the axioms of the check: Lean's only
#print axioms pbPutRequestT_ok
#print axioms pbPutResponseT_ok

end EtcdGrove
end Perennial

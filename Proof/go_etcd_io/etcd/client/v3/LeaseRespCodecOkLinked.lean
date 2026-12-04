/-
**The Lease service's frozen unary replies, restated over their instances, are protobuf's codec, closed but
for the instances' freeze laws** (#81 K-a2, S6 preparation, 2026-12-04): `pbXResponseU_codecAt`
(`LeaseRespCodec.lean`) with the instances' linked contracts. A linking module; nothing imports it.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.LeaseRespCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseGrantResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseRevokeResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponseCodecOkLinked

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


/-- **`pbLeaseGrantResponse`, restated, is protobuf's codec** (given the instance's freeze law, #37's, to come). -/
theorem pbLeaseGrantResponseU_codecOkE (hfz : leaseGrantRespFreezeLaw (GF := GF)) :
    (pbLeaseGrantResponseU (GF := GF)).CodecOkE leaseGrantRespRepEnc :=
  ProtoMsg.codecOkE_of pbLeaseGrantRespC_codecOk_linked pbLeaseGrantRespC_ownedOk_linked (pbLeaseGrantResponseU_codecAt hfz)

/-- **`pbLeaseRevokeResponse`, restated, is protobuf's codec** (given the instance's freeze law, #37's, to come). -/
theorem pbLeaseRevokeResponseU_codecOkE (hfz : leaseRevokeRespFreezeLaw (GF := GF)) :
    (pbLeaseRevokeResponseU (GF := GF)).CodecOkE leaseRevokeRespRepEnc :=
  ProtoMsg.codecOkE_of pbLeaseRevokeRespC_codecOk_linked pbLeaseRevokeRespC_ownedOk_linked (pbLeaseRevokeResponseU_codecAt hfz)

/-- **`pbLeaseTimeToLiveResponse`, restated, is protobuf's codec** (given the instance's freeze law, #37's, to come). -/
theorem pbLeaseTimeToLiveResponseU_codecOkE (hfz : leaseTTLRespFreezeLaw (GF := GF)) :
    (pbLeaseTimeToLiveResponseU (GF := GF)).CodecOkE leaseTTLRespRepEnc :=
  ProtoMsg.codecOkE_of pbLeaseTTLRespC_codecOk_linked pbLeaseTTLRespC_ownedOk_linked (pbLeaseTimeToLiveResponseU_codecAt hfz)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeaseGrantResponseU_codecOkE
#print axioms pbLeaseRevokeResponseU_codecOkE
#print axioms pbLeaseTimeToLiveResponseU_codecOkE

end EtcdGrove
end Perennial

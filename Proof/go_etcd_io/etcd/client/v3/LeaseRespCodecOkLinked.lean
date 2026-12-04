/-
**The Lease service's frozen unary replies, restated over their instances, are protobuf's codec, closed**
(#81 K-a2, S6 preparation, 2026-12-04): `pbXResponseU_codecAt` (`LeaseRespCodec.lean`) with the instances'
linked contracts and their freeze laws (#37's `etcdserverpb/PbOwnFreeze.lean`). A linking module; nothing imports it.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.LeaseRespCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseGrantResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseRevokeResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreeze
public import Proof.go_etcd_io.etcd.client.v3.LeaseLeasesRespCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseLeasesResponseCodecOkLinked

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


/-- **`pbLeaseGrantResponse`, restated, is protobuf's codec** (closed: the instance's freeze law is #37's `PbOwnFreeze`). -/
theorem pbLeaseGrantResponseU_codecOkE :
    (pbLeaseGrantResponseU (GF := GF)).CodecOkE leaseGrantRespRepEnc :=
  ProtoMsg.codecOkE_of pbLeaseGrantRespC_codecOk_linked pbLeaseGrantRespC_ownedOk_linked (pbLeaseGrantResponseU_codecAt (fun l c => leaseGrantRespOwnC_freeze l c ⊤))

/-- **`pbLeaseRevokeResponse`, restated, is protobuf's codec** (closed: the instance's freeze law is #37's `PbOwnFreeze`). -/
theorem pbLeaseRevokeResponseU_codecOkE :
    (pbLeaseRevokeResponseU (GF := GF)).CodecOkE leaseRevokeRespRepEnc :=
  ProtoMsg.codecOkE_of pbLeaseRevokeRespC_codecOk_linked pbLeaseRevokeRespC_ownedOk_linked (pbLeaseRevokeResponseU_codecAt (fun l c => leaseRevokeRespOwnC_freeze l c ⊤))

/-- **`pbLeaseTimeToLiveResponse`, restated, is protobuf's codec** (closed: the instance's freeze law is #37's `PbOwnFreeze`). -/
theorem pbLeaseTimeToLiveResponseU_codecOkE :
    (pbLeaseTimeToLiveResponseU (GF := GF)).CodecOkE leaseTTLRespRepEnc :=
  ProtoMsg.codecOkE_of pbLeaseTTLRespC_codecOk_linked pbLeaseTTLRespC_ownedOk_linked (pbLeaseTimeToLiveResponseU_codecAt (fun l c => leaseTTLRespOwnC_freeze l c ⊤))

/-- **`pbLeaseLeasesResponse`, restated, is protobuf's codec** (closed: the instance's freeze law is #37's). -/
theorem pbLeaseLeasesResponseU_codecOkE :
    (pbLeaseLeasesResponseU (GF := GF)).CodecOkE leaseLeasesRespRepEnc :=
  ProtoMsg.codecOkE_of pbLeaseLeasesRespC_codecOk_linked pbLeaseLeasesRespC_ownedOk_linked
    pbLeaseLeasesResponseU_codecAt

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeaseGrantResponseU_codecOkE
#print axioms pbLeaseRevokeResponseU_codecOkE
#print axioms pbLeaseTimeToLiveResponseU_codecOkE
#print axioms pbLeaseLeasesResponseU_codecOkE

end EtcdGrove
end Perennial

/-
**The Lease service's request models, restated over their instances, are protobuf's codec** (#81 K-a2, step
S6, 2026-12-04): the bridges of `LeaseRequestCodec.lean` with the instances' linked contracts
(`etcdserverpb/PbLease*RequestCodecOkLinked.lean`), closed but for the frozen ones' freeze laws (#37's). A
linking module; nothing imports it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeReq
public import Proof.go_etcd_io.etcd.client.v3.LeaseRequestCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseGrantRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseRevokeRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseLeasesRequestCodecOkLinked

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

/-- **The lease-grant request model, restated, is protobuf's codec.** -/
theorem pbLeaseGrantRequestU_codecOkE : (pbLeaseGrantRequestU (GF := GF)).CodecOkE leaseGrantReqEncU :=
  ProtoMsg.codecOkE_of pbLeaseGrantReqC_codecOk_linked pbLeaseGrantReqC_ownedOk_linked
    pbLeaseGrantRequestU_codecAt

/-- **The lease-revoke request model, restated, is protobuf's codec** (given the instance's freeze law). -/
theorem pbLeaseRevokeRequestU_codecOkE :
    (pbLeaseRevokeRequestU (GF := GF)).CodecOkE leaseRevokeReqEncU :=
  ProtoMsg.codecOkE_of pbLeaseRevokeReqC_codecOk_linked pbLeaseRevokeReqC_ownedOk_linked
    (pbLeaseRevokeRequestU_codecAt (fun l c => leaseRevokeReqOwnC_freeze l c ⊤))

/-- **The lease time-to-live request model, restated, is protobuf's codec.** -/
theorem pbLeaseTimeToLiveRequestU_codecOkE :
    (pbLeaseTimeToLiveRequestU (GF := GF)).CodecOkE leaseTTLReqEncU :=
  ProtoMsg.codecOkE_of pbLeaseTTLReqC_codecOk_linked pbLeaseTTLReqC_ownedOk_linked
    pbLeaseTimeToLiveRequestU_codecAt

/-- **The lease-list request model, restated, is protobuf's codec** (given the instance's freeze law). -/
theorem pbLeaseLeasesRequestU_codecOkE :
    (pbLeaseLeasesRequestU (GF := GF)).CodecOkE leaseLeasesReqEncU :=
  ProtoMsg.codecOkE_of pbLeaseLeasesReqC_codecOk_linked pbLeaseLeasesReqC_ownedOk_linked
    (pbLeaseLeasesRequestU_codecAt (fun l c => leaseLeasesReqOwnC_freeze l c ⊤))

end linked

-- the axioms of the check: Lean's only
#print axioms pbLeaseGrantRequestU_codecOkE
#print axioms pbLeaseRevokeRequestU_codecOkE
#print axioms pbLeaseTimeToLiveRequestU_codecOkE
#print axioms pbLeaseLeasesRequestU_codecOkE

end EtcdGrove
end Perennial

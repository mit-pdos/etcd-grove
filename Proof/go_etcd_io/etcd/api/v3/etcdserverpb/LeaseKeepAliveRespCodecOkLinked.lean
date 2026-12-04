/-
**The lease keep-alive stream's replies, restated over their instance, are protobuf's codec, closed**
(#81 K-a2, S6 preparation, 2026-12-04): `pbLeaseKeepAliveResponseU_codecAt` (`LeaseKeepAliveRespCodec.lean`)
with the instance's linked contracts. No hypothesis (the receiver's copy is owned). A linking module;
nothing imports it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveRespCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveResponseCodecOkLinked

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


/-- **`pbLeaseKeepAliveResponse`, restated, is protobuf's codec** (closed). -/
theorem pbLeaseKeepAliveResponseU_codecOkE :
    (pbLeaseKeepAliveResponseU (GF := GF)).CodecOkE kaRespRepEnc :=
  StreamMsg.codecOkE_of pbLeaseKeepAliveRespC_codecOk_linked pbLeaseKeepAliveRespC_ownedOk_linked (pbLeaseKeepAliveResponseU_codecAt)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeaseKeepAliveResponseU_codecOkE

end EtcdGrove
end Perennial

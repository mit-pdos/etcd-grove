/-
**The lease keep-alive stream's requests, restated over their instance, are protobuf's codec on their wire
part, closed** (#81 K-a2, S6 preparation, decision (A), 2026-12-04): `pbLeaseKeepAliveRequestU_codecAtW`
(`LeaseKeepAliveReqCodec.lean`) with the instance's linked contracts. No hypothesis (the receiver's copy is
owned). A linking module; nothing imports it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveReqCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveRequestCodecOkLinked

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
variable [models_lab.pbcodec.Assumptions]

/-- **`pbLeaseKeepAliveRequestU`, restated, is protobuf's codec on its wire part** (closed). -/
theorem pbLeaseKeepAliveRequestU_codecOkW :
    (pbLeaseKeepAliveRequestU (GF := GF)).CodecOkW kaReqWire kaReqEnc :=
  StreamMsg.codecOkW_of pbLeaseKeepAliveReqC_codecOk_linked pbLeaseKeepAliveReqC_ownedOk_linked
    pbLeaseKeepAliveRequestU_codecAtW

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeaseKeepAliveRequestU_codecOkW

end EtcdGrove
end Perennial

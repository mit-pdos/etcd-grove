/-
**The watch stream's requests and responses, restated over their instances, are protobuf's codec on their
wire parts, closed** (#81 K-a2, S6 preparation, decision (A), 2026-12-04): `pbWatchRequestU_codecAtW`
(`WatchReqCodec.lean`) and `pbWatchResponseU_codecAtW` (`WatchRespCodec.lean`) with the instances' linked
contracts. No hypothesis (the response's freeze law is #37's, landed, and used only by the producer's route).
A linking module; nothing imports it.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchReqCodec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchRespCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchResponseCodecOkLinked

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI go_etcd_io.etcd.api.v3

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

/-- **`pbWatchRequest`, restated, is protobuf's codec on its wire part** (closed). -/
theorem pbWatchRequestU_codecOkW :
    (pbWatchRequestU (GF := GF)).CodecOkW watchReqWire watchReqEnc :=
  StreamMsg.codecOkW_of pbWatchReqC_codecOk_linked pbWatchReqC_ownedOk_linked
    pbWatchRequestU_codecAtW

/-- **`pbWatchResponse`, restated, is protobuf's codec on its wire part** (closed). -/
theorem pbWatchResponseU_codecOkW :
    (pbWatchResponseU (GF := GF)).CodecOkW watchRespWire watchRespEnc :=
  StreamMsg.codecOkW_of pbWatchRespC_codecOk_linked pbWatchRespC_ownedOk_linked
    pbWatchResponseU_codecAtW

end linked

-- the axioms of the checks: Lean's only
#print axioms pbWatchRequestU_codecOkW
#print axioms pbWatchResponseU_codecOkW

end v3rpc
end EtcdGrove
end Perennial

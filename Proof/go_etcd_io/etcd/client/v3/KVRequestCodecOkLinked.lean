/-
**The KV service's unary request models, restated over their instances, are protobuf's codec** (#81 K-a2,
step S6, 2026-12-04): the bridges of `KVRequestCodec.lean` with the instances' linked contracts
(`etcdserverpb/Pb{Put,Range,DeleteRange,Compaction}RequestCodecOkLinked.lean`), closed but for the frozen
ones' freeze laws (#37's). A linking module; nothing imports it.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbOwnFreezeReq
public import Proof.go_etcd_io.etcd.client.v3.KVRequestCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionRequestCodecOkLinked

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

theorem pbPutRequestU_codecOkE :
    (pbPutRequestU (GF := GF)).CodecOkE putReqEncU :=
  ProtoMsg.codecOkE_of pbPutReqC_codecOk_linked pbPutReqC_ownedOk_linked (pbPutRequestU_codecAt (fun l c => putReqOwnC_freeze l c ⊤))

theorem pbRangeRequestU_codecOkE :
    (pbRangeRequestU (GF := GF)).CodecOkE rangeReqEncU :=
  ProtoMsg.codecOkE_of pbRangeReqC_codecOk_linked pbRangeReqC_ownedOk_linked (pbRangeRequestU_codecAt (fun l c => rangeReqOwnC_freeze l c ⊤))

theorem pbDeleteRangeRequestU_codecOkE :
    (pbDeleteRangeRequestU (GF := GF)).CodecOkE delRangeReqEncU :=
  ProtoMsg.codecOkE_of pbDelRangeReqC_codecOk_linked pbDelRangeReqC_ownedOk_linked
    (pbDeleteRangeRequestU_codecAt (fun l c => delRangeReqOwnC_freeze l c ⊤))

theorem pbCompactionRequestU_codecOkE : (pbCompactionRequestU (GF := GF)).CodecOkE compactReqEncU :=
  ProtoMsg.codecOkE_of pbCompactReqC_codecOk_linked pbCompactReqC_ownedOk_linked pbCompactionRequestU_codecAt

end linked

-- the axioms of the check: Lean's only
#print axioms pbPutRequestU_codecOkE
#print axioms pbRangeRequestU_codecOkE
#print axioms pbDeleteRangeRequestU_codecOkE
#print axioms pbCompactionRequestU_codecOkE

end EtcdGrove
end Perennial

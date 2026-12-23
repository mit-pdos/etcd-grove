/-
**The size triples of the replies whose header is lent, closed** (#81 s8r2, W-b, coordinator-E #81 7430111726):
`ResponseHeader.PbModelSize.wp_proofLent` and each reply's `PbModelSize.wp_proofHdrLent` (`PutResponse`,
`DeleteRangeResponse`, `RangeResponse`, `TxnResponse`, `CompactionResponse`, `LeaseGrantResponse`,
`LeaseRevokeResponse`) applied to the proofs of their callees (`mvccpb.KeyValue`'s and `ResponseOp`'s frozen size,
linked in `PbTxnResponseCodecOkLinked.lean` and the modules it imports), over `models.lab`'s `pbcodec` and
`sync/atomic`. None rests on an axiom of this repository. A linking module.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseRevokeResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__PbModelSizePart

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

open models_lab.pbcodec in
theorem ResponseHeader.wp_PbModelSizeLent : ResponseHeader.PbModelSize.specLent (GF := GF) (hG := hG) :=
  ResponseHeader.PbModelSize.wp_proofLent SizeVarint.wp _root_.Perennial.sync.atomic.wp_StoreInt32

open models_lab.pbcodec in
theorem PutResponse.wp_PbModelSizeHdrLent : PutResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG) :=
  PutResponse.PbModelSize.wp_proofHdrLent SizeVarint.wp _root_.Perennial.sync.atomic.wp_StoreInt32
    ResponseHeader.wp_PbModelSizeLent mvccpb.KeyValue.wp_PbModelSize

open models_lab.pbcodec in
theorem DeleteRangeResponse.wp_PbModelSizeHdrLent :
    DeleteRangeResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG) :=
  DeleteRangeResponse.PbModelSize.wp_proofHdrLent SizeVarint.wp _root_.Perennial.sync.atomic.wp_StoreInt32
    ResponseHeader.wp_PbModelSizeLent mvccpb.KeyValue.wp_PbModelSize

open models_lab.pbcodec in
theorem RangeResponse.wp_PbModelSizeHdrLent : RangeResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG) :=
  RangeResponse.PbModelSize.wp_proofHdrLent SizeVarint.wp EncodeBool.wp _root_.Perennial.sync.atomic.wp_StoreInt32
    ResponseHeader.wp_PbModelSizeLent mvccpb.KeyValue.wp_PbModelSize

open models_lab.pbcodec in
theorem TxnResponse.wp_PbModelSizeHdrLent : TxnResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG) :=
  TxnResponse.PbModelSize.wp_proofHdrLent SizeVarint.wp EncodeBool.wp _root_.Perennial.sync.atomic.wp_StoreInt32
    ResponseHeader.wp_PbModelSizeLent ResponseOp.wp_PbModelSize

/-! `proto.Size` of a put request, and of a partly filled read-only transaction reply. -/

open models_lab.pbcodec in
theorem PutRequest.wp_PbModelSizeShared : PutRequest.PbModelSize.specShared (GF := GF) (hG := hG) :=
  PutRequest.PbModelSize.wp_proofShared SizeVarint.wp EncodeBool.wp _root_.Perennial.sync.atomic.wp_StoreInt32

open models_lab.pbcodec in
theorem ResponseOp.wp_PbModelSizePart : ResponseOp.PbModelSize.specPart (GF := GF) (hG := hG) :=
  ResponseOp.PbModelSize.wp_proofPart SizeVarint.wp _root_.Perennial.sync.atomic.wp_StoreInt32
    RangeResponse.PbModelSize.wp_proofNil ResponseOp.wp_PbModelSize

open models_lab.pbcodec in
theorem TxnResponse.wp_PbModelSizePart : TxnResponse.PbModelSize.specPart (GF := GF) (hG := hG) :=
  TxnResponse.PbModelSize.wp_proofPart SizeVarint.wp EncodeBool.wp _root_.Perennial.sync.atomic.wp_StoreInt32
    ResponseHeader.wp_PbModelSizeLent ResponseOp.wp_PbModelSizePart

open models_lab.pbcodec in
theorem CompactionResponse.wp_PbModelSizeHdrLent :
    CompactionResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG) :=
  CompactionResponse.PbModelSize.wp_proofHdrLent SizeVarint.wp _root_.Perennial.sync.atomic.wp_StoreInt32
    ResponseHeader.wp_PbModelSizeLent

open models_lab.pbcodec in
theorem LeaseGrantResponse.wp_PbModelSizeHdrLent :
    LeaseGrantResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG) :=
  LeaseGrantResponse.PbModelSize.wp_proofHdrLent SizeVarint.wp _root_.Perennial.sync.atomic.wp_StoreInt32
    ResponseHeader.wp_PbModelSizeLent

open models_lab.pbcodec in
theorem LeaseRevokeResponse.wp_PbModelSizeHdrLent :
    LeaseRevokeResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG) :=
  LeaseRevokeResponse.PbModelSize.wp_proofHdrLent SizeVarint.wp _root_.Perennial.sync.atomic.wp_StoreInt32
    ResponseHeader.wp_PbModelSizeLent

end linked

#print axioms PutResponse.wp_PbModelSizeHdrLent
#print axioms TxnResponse.wp_PbModelSizeHdrLent
#print axioms PutRequest.wp_PbModelSizeShared
#print axioms TxnResponse.wp_PbModelSizePart
#print axioms LeaseGrantResponse.wp_PbModelSizeHdrLent

end EtcdGrove
end Perennial

/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.RangeResponse`, closed** (#37 S4.3, by the S4.1 recipe, 2026-12-03):
`pbRangeRespC_codecOk` and `pbRangeRespC_ownedOk` (`PbRangeResponseCodecOk.lean`) applied to the proofs of
`RangeResponse`'s generated methods and of its sub-messages' (`ResponseHeader`, `mvccpb.KeyValue`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). Also (#101 item 7, 2026-12-21)
`pbRangeRespC_mergeOk_linked`, `PbMergeOk` at `RangeResponse` (`PbRangeResponseMerge.lean`: `proto.Merge`'s).
A linking module.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelReset
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelSelf
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelMerge
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponseMerge
public import Proof.google_golang_org.protobuf.proto.PbMarshalFailTotal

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
theorem RangeResponse.wp_PbModelSize : RangeResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  RangeResponse.PbModelSize.wp_proof SizeVarint.wp EncodeBool.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    mvccpb.KeyValue.wp_PbModelSize

open models_lab.pbcodec in
theorem RangeResponse.wp_PbModelSizeOwned : RangeResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  RangeResponse.PbModelSize.wp_proofOwned SizeVarint.wp EncodeBool.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    mvccpb.KeyValue.wp_PbModelSize

open models_lab.pbcodec in
theorem RangeResponse.wp_PbModelAppend : RangeResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  RangeResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp EncodeBool.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend mvccpb.KeyValue.wp_PbModelSize mvccpb.KeyValue.wp_PbModelAppend

open models_lab.pbcodec in
theorem RangeResponse.wp_PbModelUnmarshal : RangeResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  RangeResponse.PbModelUnmarshal.wp_proof
    (RangeResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (RangeResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ConsumeVarint.wp mvccpb.KeyValue.wp_PbModelDecode))

theorem RangeResponse.wp_PbModelClone : RangeResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  RangeResponse.PbModelClone.wp_proof
    (RangeResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof
      mvccpb.KeyValue.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.RangeResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbRangeRespC_codecOk_linked : PbCodecOk (pbRangeRespC (GF := GF)) :=
  pbRangeRespC_codecOk RangeResponse.wp_PbModelSize RangeResponse.wp_PbModelAppend
    RangeResponse.PbModelIsInit.wp_proof RangeResponse.PbModelIsNil.wp_proof RangeResponse.wp_PbModelUnmarshal
    RangeResponse.wp_PbModelClone

/-- **`etcdserverpb.RangeResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbRangeRespC_ownedOk_linked : PbOwnedOk (pbRangeRespC (GF := GF)) pbRangeRespO :=
  pbRangeRespC_ownedOk RangeResponse.wp_PbModelSizeOwned RangeResponse.wp_PbModelAppend
    RangeResponse.PbModelIsInit.wp_proof RangeResponse.PbModelIsNil.wp_proof RangeResponse.wp_PbModelUnmarshal
    RangeResponse.PbModelReset.wp_proof

/-- **`pbRangeRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbRangeRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbRangeRespC (GF := GF)) pbRangeRespO :=
  pbMarshalFailOk_of_total _ _ pbRangeRespC_codecOk_linked
    pbRangeRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem RangeResponse.wp_PbModelAppendExact : RangeResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  RangeResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp EncodeBool.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend mvccpb.KeyValue.wp_PbModelSize mvccpb.KeyValue.wp_PbModelAppend

/-- **`etcdserverpb.RangeResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over
the linked proofs: a repeated field, whose contents have no size bound. -/
theorem pbRangeRespC_exactOk_linked : PbExactOk (pbRangeRespC (GF := GF)) pbRangeRespO
    (fun c => (pbRangeRespC (GF := GF)).data.marshals ((pbRangeRespC (GF := GF)).data.modelOf c)) :=
  pbRangeRespC_exactOk RangeResponse.wp_PbModelSize RangeResponse.wp_PbModelSizeOwned
    RangeResponse.wp_PbModelAppendExact

theorem RangeResponse.wp_PbModelMerge : RangeResponse.PbModelMerge.spec (GF := GF) (hG := hG) :=
  RangeResponse.PbModelMerge.wp_proof
    (RangeResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof
      mvccpb.KeyValue.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.RangeResponse`'s generated merge methods meet `PbMergeOk`** (#101 item 7: `proto.Merge`
at `RangeResponse`, `PbRangeResponseMerge.lean`), over their linked proofs. -/
theorem pbRangeRespC_mergeOk_linked : PbMergeOk (pbRangeRespC (GF := GF)) pbRangeRespMerge :=
  pbRangeRespC_mergeOk RangeResponse.PbModelSelf.wp_proof RangeResponse.wp_PbModelMerge

end linked

-- the axioms of the checks: Lean's only
#print axioms pbRangeRespC_codecOk_linked
#print axioms pbRangeRespC_ownedOk_linked
#print axioms pbRangeRespC_exactOk_linked
#print axioms pbRangeRespC_marshalFailOk_linked
#print axioms pbRangeRespC_mergeOk_linked

end EtcdGrove
end Perennial

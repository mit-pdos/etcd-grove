/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.RangeStreamResponse`, closed** (#101 item 7, by the S4.1 recipe, 2026-12-21):
`pbRangeStreamRespC_codecOk` and `pbRangeStreamRespC_ownedOk` (`PbRangeStreamResponseCodecOk.lean`) applied to the proofs of
`RangeStreamResponse`'s generated methods and of its sub-message's (`RangeResponse`, linked in
`PbRangeResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeStreamResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse__PbModelReset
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
theorem RangeStreamResponse.wp_PbModelSize : RangeStreamResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  RangeStreamResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 RangeResponse.wp_PbModelSize

open models_lab.pbcodec in
theorem RangeStreamResponse.wp_PbModelSizeOwned : RangeStreamResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  RangeStreamResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 RangeResponse.wp_PbModelSize

open models_lab.pbcodec in
theorem RangeStreamResponse.wp_PbModelAppend : RangeStreamResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  RangeStreamResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp RangeResponse.wp_PbModelSize
    RangeResponse.wp_PbModelAppend

open models_lab.pbcodec in
theorem RangeStreamResponse.wp_PbModelAppendExact : RangeStreamResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  RangeStreamResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp RangeResponse.wp_PbModelSize
    RangeResponse.wp_PbModelAppendExact

open models_lab.pbcodec in
theorem RangeStreamResponse.wp_PbModelUnmarshal : RangeStreamResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  RangeStreamResponse.PbModelUnmarshal.wp_proof
    (RangeStreamResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (RangeStreamResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        (RangeResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
          (RangeResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
            ResponseHeader.wp_PbModelDecode ConsumeVarint.wp mvccpb.KeyValue.wp_PbModelDecode))))

theorem RangeStreamResponse.wp_PbModelClone : RangeStreamResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  RangeStreamResponse.PbModelClone.wp_proof
    (RangeStreamResponse.PbModelMergeFrom.wp_proof
      (RangeResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof
        mvccpb.KeyValue.PbModelMergeFrom.wp_proof))

/-- **`etcdserverpb.RangeStreamResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbRangeStreamRespC_codecOk_linked : PbCodecOk (pbRangeStreamRespC (GF := GF)) :=
  pbRangeStreamRespC_codecOk RangeStreamResponse.wp_PbModelSize RangeStreamResponse.wp_PbModelAppend
    RangeStreamResponse.PbModelIsInit.wp_proof RangeStreamResponse.PbModelIsNil.wp_proof RangeStreamResponse.wp_PbModelUnmarshal
    RangeStreamResponse.wp_PbModelClone

/-- **`etcdserverpb.RangeStreamResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbRangeStreamRespC_ownedOk_linked : PbOwnedOk (pbRangeStreamRespC (GF := GF)) pbRangeStreamRespO :=
  pbRangeStreamRespC_ownedOk RangeStreamResponse.wp_PbModelSizeOwned RangeStreamResponse.wp_PbModelAppend
    RangeStreamResponse.PbModelIsInit.wp_proof RangeStreamResponse.PbModelIsNil.wp_proof RangeStreamResponse.wp_PbModelUnmarshal
    RangeStreamResponse.PbModelReset.wp_proof

/-- **`pbRangeStreamRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbRangeStreamRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbRangeStreamRespC (GF := GF)) pbRangeStreamRespO :=
  pbMarshalFailOk_of_total _ _ pbRangeStreamRespC_codecOk_linked
    pbRangeStreamRespC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.RangeStreamResponse`'s generated marshal writes the content's encoding at every size**
(`PbExactSeqOk`), over the linked proofs. -/
theorem pbRangeStreamRespC_exactSeqOk_linked :
    PbExactSeqOk (pbRangeStreamRespC (GF := GF)) pbRangeStreamRespO (fun _ => True) :=
  pbRangeStreamRespC_exactSeqOk RangeStreamResponse.wp_PbModelSize RangeStreamResponse.wp_PbModelSizeOwned
    RangeStreamResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbRangeStreamRespC_codecOk_linked
#print axioms pbRangeStreamRespC_ownedOk_linked
#print axioms pbRangeStreamRespC_marshalFailOk_linked
#print axioms pbRangeStreamRespC_exactSeqOk_linked

end EtcdGrove
end Perennial

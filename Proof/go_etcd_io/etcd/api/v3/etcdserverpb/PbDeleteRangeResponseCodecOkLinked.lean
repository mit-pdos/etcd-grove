/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.DeleteRangeResponse`, closed** (#37 S4.3, by the S4.1 recipe, 2026-12-03):
`pbDelRangeRespC_codecOk` and `pbDelRangeRespC_ownedOk` (`PbDeleteRangeResponseCodecOk.lean`) applied to the proofs of
`DeleteRangeResponse`'s generated methods and of its sub-messages' (`ResponseHeader`, `mvccpb.KeyValue`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelReset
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
theorem DeleteRangeResponse.wp_PbModelSize : DeleteRangeResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  DeleteRangeResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    mvccpb.KeyValue.wp_PbModelSize

open models_lab.pbcodec in
theorem DeleteRangeResponse.wp_PbModelSizeOwned : DeleteRangeResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  DeleteRangeResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    mvccpb.KeyValue.wp_PbModelSize

open models_lab.pbcodec in
theorem DeleteRangeResponse.wp_PbModelAppend : DeleteRangeResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  DeleteRangeResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend mvccpb.KeyValue.wp_PbModelSize mvccpb.KeyValue.wp_PbModelAppend

open models_lab.pbcodec in
theorem DeleteRangeResponse.wp_PbModelUnmarshal : DeleteRangeResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  DeleteRangeResponse.PbModelUnmarshal.wp_proof
    (DeleteRangeResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (DeleteRangeResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ConsumeVarint.wp mvccpb.KeyValue.wp_PbModelDecode))

theorem DeleteRangeResponse.wp_PbModelClone : DeleteRangeResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  DeleteRangeResponse.PbModelClone.wp_proof
    (DeleteRangeResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof
      mvccpb.KeyValue.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.DeleteRangeResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbDelRangeRespC_codecOk_linked : PbCodecOk (pbDelRangeRespC (GF := GF)) :=
  pbDelRangeRespC_codecOk DeleteRangeResponse.wp_PbModelSize DeleteRangeResponse.wp_PbModelAppend
    DeleteRangeResponse.PbModelIsInit.wp_proof DeleteRangeResponse.PbModelIsNil.wp_proof DeleteRangeResponse.wp_PbModelUnmarshal
    DeleteRangeResponse.wp_PbModelClone

/-- **`etcdserverpb.DeleteRangeResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbDelRangeRespC_ownedOk_linked : PbOwnedOk (pbDelRangeRespC (GF := GF)) pbDelRangeRespO :=
  pbDelRangeRespC_ownedOk DeleteRangeResponse.wp_PbModelSizeOwned DeleteRangeResponse.wp_PbModelAppend
    DeleteRangeResponse.PbModelIsInit.wp_proof DeleteRangeResponse.PbModelIsNil.wp_proof DeleteRangeResponse.wp_PbModelUnmarshal
    DeleteRangeResponse.PbModelReset.wp_proof

/-- **`pbDelRangeRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbDelRangeRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbDelRangeRespC (GF := GF)) pbDelRangeRespO :=
  pbMarshalFailOk_of_total _ _ pbDelRangeRespC_codecOk_linked
    pbDelRangeRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem DeleteRangeResponse.wp_PbModelAppendExact : DeleteRangeResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  DeleteRangeResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend mvccpb.KeyValue.wp_PbModelSize mvccpb.KeyValue.wp_PbModelAppend

/-- **`etcdserverpb.DeleteRangeResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbDelRangeRespC_exactOk_linked : PbExactOk (pbDelRangeRespC (GF := GF)) pbDelRangeRespO
    (fun c => (pbDelRangeRespC (GF := GF)).data.marshals ((pbDelRangeRespC (GF := GF)).data.modelOf c)) :=
  pbDelRangeRespC_exactOk DeleteRangeResponse.wp_PbModelSize DeleteRangeResponse.wp_PbModelSizeOwned DeleteRangeResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbDelRangeRespC_codecOk_linked
#print axioms pbDelRangeRespC_ownedOk_linked
#print axioms pbDelRangeRespC_exactOk_linked
#print axioms pbDelRangeRespC_marshalFailOk_linked

end EtcdGrove
end Perennial

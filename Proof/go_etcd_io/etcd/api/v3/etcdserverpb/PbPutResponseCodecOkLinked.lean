/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.PutResponse`, closed** (#37 S4.1, 2026-12-03):
`pbPutRespC_codecOk` and `pbPutRespC_ownedOk` (`PbPutResponseCodecOk.lean`) applied to the proofs of
`PutResponse`'s generated methods and of its sub-messages' (`ResponseHeader`, `mvccpb.KeyValue`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutResponse__PbModelReset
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
theorem ResponseHeader.wp_PbModelSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG) :=
  ResponseHeader.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

open models_lab.pbcodec in
theorem ResponseHeader.wp_PbModelAppend : ResponseHeader.PbModelAppend.spec (GF := GF) (hG := hG) :=
  ResponseHeader.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp

open models_lab.pbcodec in
theorem ResponseHeader.wp_PbModelDecode : ResponseHeader.PbModelDecode.spec (GF := GF) (hG := hG) :=
  ResponseHeader.PbModelDecode.wp_proof ConsumeFieldTag.wp
    (ResponseHeader.PbModelDecodeField.wp_proof ConsumeVarint.wp SkipField.wp AppendTag.wp)

open models_lab.pbcodec in
theorem mvccpb.KeyValue.wp_PbModelSize : mvccpb.KeyValue.PbModelSize.spec (GF := GF) (hG := hG) :=
  mvccpb.KeyValue.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

open models_lab.pbcodec in
theorem mvccpb.KeyValue.wp_PbModelAppend : mvccpb.KeyValue.PbModelAppend.spec (GF := GF) (hG := hG) :=
  mvccpb.KeyValue.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp AppendBytes.wp

open models_lab.pbcodec in
theorem mvccpb.KeyValue.wp_PbModelDecode : mvccpb.KeyValue.PbModelDecode.spec (GF := GF) (hG := hG) :=
  mvccpb.KeyValue.PbModelDecode.wp_proof ConsumeFieldTag.wp
    (mvccpb.KeyValue.PbModelDecodeField.wp_proof ConsumeVarint.wp ConsumeBytes.wp CopyBytesOrNil.wp
      SkipField.wp AppendTag.wp)

open models_lab.pbcodec in
theorem PutResponse.wp_PbModelSize : PutResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  PutResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize mvccpb.KeyValue.wp_PbModelSize

open models_lab.pbcodec in
theorem PutResponse.wp_PbModelSizeOwned : PutResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  PutResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize mvccpb.KeyValue.wp_PbModelSize

open models_lab.pbcodec in
theorem PutResponse.wp_PbModelAppend : PutResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  PutResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend mvccpb.KeyValue.wp_PbModelSize mvccpb.KeyValue.wp_PbModelAppend

open models_lab.pbcodec in
theorem PutResponse.wp_PbModelUnmarshal : PutResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  PutResponse.PbModelUnmarshal.wp_proof
    (PutResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (PutResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode mvccpb.KeyValue.wp_PbModelDecode))

theorem PutResponse.wp_PbModelClone : PutResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  PutResponse.PbModelClone.wp_proof
    (PutResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof
      mvccpb.KeyValue.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.PutResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbPutRespC_codecOk_linked : PbCodecOk (pbPutRespC (GF := GF)) :=
  pbPutRespC_codecOk PutResponse.wp_PbModelSize PutResponse.wp_PbModelAppend
    PutResponse.PbModelIsInit.wp_proof PutResponse.PbModelIsNil.wp_proof PutResponse.wp_PbModelUnmarshal
    PutResponse.wp_PbModelClone

/-- **`etcdserverpb.PutResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbPutRespC_ownedOk_linked : PbOwnedOk (pbPutRespC (GF := GF)) pbPutRespO :=
  pbPutRespC_ownedOk PutResponse.wp_PbModelSizeOwned PutResponse.wp_PbModelAppend
    PutResponse.PbModelIsInit.wp_proof PutResponse.PbModelIsNil.wp_proof PutResponse.wp_PbModelUnmarshal
    PutResponse.PbModelReset.wp_proof

/-- **`pbPutRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbPutRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbPutRespC (GF := GF)) pbPutRespO :=
  pbMarshalFailOk_of_total _ _ pbPutRespC_codecOk_linked
    pbPutRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem PutResponse.wp_PbModelAppendExact : PutResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  PutResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend mvccpb.KeyValue.wp_PbModelSize mvccpb.KeyValue.wp_PbModelAppend

/-- **`etcdserverpb.PutResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbPutRespC_exactOk_linked : PbExactOk (pbPutRespC (GF := GF)) pbPutRespO
    (fun c => (pbPutRespC (GF := GF)).data.marshals ((pbPutRespC (GF := GF)).data.modelOf c)) :=
  pbPutRespC_exactOk PutResponse.wp_PbModelSize PutResponse.wp_PbModelSizeOwned PutResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbPutRespC_codecOk_linked
#print axioms pbPutRespC_ownedOk_linked
#print axioms pbPutRespC_exactOk_linked
#print axioms pbPutRespC_marshalFailOk_linked

end EtcdGrove
end Perennial

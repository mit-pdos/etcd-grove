/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.HashKVResponse`, closed** (#37 S4.3 batch I, by the S4.1 recipe, 2026-12-04):
`pbHashKVRespC_codecOk` and `pbHashKVRespC_ownedOk` (`PbHashKVResponseCodecOk.lean`) applied to the proofs of
`HashKVResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashKVResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse__PbModelReset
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
theorem HashKVResponse.wp_PbModelSize : HashKVResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  HashKVResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem HashKVResponse.wp_PbModelSizeOwned : HashKVResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  HashKVResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem HashKVResponse.wp_PbModelAppend : HashKVResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  HashKVResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem HashKVResponse.wp_PbModelUnmarshal : HashKVResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  HashKVResponse.PbModelUnmarshal.wp_proof
    (HashKVResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (HashKVResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ConsumeVarint.wp))

theorem HashKVResponse.wp_PbModelClone : HashKVResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  HashKVResponse.PbModelClone.wp_proof
    (HashKVResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.HashKVResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbHashKVRespC_codecOk_linked : PbCodecOk (pbHashKVRespC (GF := GF)) :=
  pbHashKVRespC_codecOk HashKVResponse.wp_PbModelSize HashKVResponse.wp_PbModelAppend
    HashKVResponse.PbModelIsInit.wp_proof HashKVResponse.PbModelIsNil.wp_proof HashKVResponse.wp_PbModelUnmarshal
    HashKVResponse.wp_PbModelClone

/-- **`etcdserverpb.HashKVResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbHashKVRespC_ownedOk_linked : PbOwnedOk (pbHashKVRespC (GF := GF)) pbHashKVRespO :=
  pbHashKVRespC_ownedOk HashKVResponse.wp_PbModelSizeOwned HashKVResponse.wp_PbModelAppend
    HashKVResponse.PbModelIsInit.wp_proof HashKVResponse.PbModelIsNil.wp_proof HashKVResponse.wp_PbModelUnmarshal
    HashKVResponse.PbModelReset.wp_proof

/-- **`pbHashKVRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbHashKVRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbHashKVRespC (GF := GF)) pbHashKVRespO :=
  pbMarshalFailOk_of_total _ _ pbHashKVRespC_codecOk_linked
    pbHashKVRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem HashKVResponse.wp_PbModelAppendExact : HashKVResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  HashKVResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.HashKVResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbHashKVRespC_exactOk_linked : PbExactOk (pbHashKVRespC (GF := GF)) pbHashKVRespO
    (fun c => (pbHashKVRespC (GF := GF)).data.marshals ((pbHashKVRespC (GF := GF)).data.modelOf c)) :=
  pbHashKVRespC_exactOk HashKVResponse.wp_PbModelSize HashKVResponse.wp_PbModelSizeOwned HashKVResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbHashKVRespC_codecOk_linked
#print axioms pbHashKVRespC_ownedOk_linked
#print axioms pbHashKVRespC_exactOk_linked
#print axioms pbHashKVRespC_marshalFailOk_linked

end EtcdGrove
end Perennial

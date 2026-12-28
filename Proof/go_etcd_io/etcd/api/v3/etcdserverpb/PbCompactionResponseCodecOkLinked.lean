/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.CompactionResponse`, closed** (#37 S4.3, by the S4.1 recipe, 2026-12-03):
`pbCompactRespC_codecOk` and `pbCompactRespC_ownedOk` (`PbCompactionResponseCodecOk.lean`) applied to the proofs of
`CompactionResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse__PbModelReset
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
theorem CompactionResponse.wp_PbModelSize : CompactionResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  CompactionResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem CompactionResponse.wp_PbModelSizeOwned : CompactionResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  CompactionResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem CompactionResponse.wp_PbModelAppend : CompactionResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  CompactionResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem CompactionResponse.wp_PbModelUnmarshal : CompactionResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  CompactionResponse.PbModelUnmarshal.wp_proof
    (CompactionResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (CompactionResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode))

theorem CompactionResponse.wp_PbModelClone : CompactionResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  CompactionResponse.PbModelClone.wp_proof
    (CompactionResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.CompactionResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbCompactRespC_codecOk_linked : PbCodecOk (pbCompactRespC (GF := GF)) :=
  pbCompactRespC_codecOk CompactionResponse.wp_PbModelSize CompactionResponse.wp_PbModelAppend
    CompactionResponse.PbModelIsInit.wp_proof CompactionResponse.PbModelIsNil.wp_proof CompactionResponse.wp_PbModelUnmarshal
    CompactionResponse.wp_PbModelClone

/-- **`etcdserverpb.CompactionResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbCompactRespC_ownedOk_linked : PbOwnedOk (pbCompactRespC (GF := GF)) pbCompactRespO :=
  pbCompactRespC_ownedOk CompactionResponse.wp_PbModelSizeOwned CompactionResponse.wp_PbModelAppend
    CompactionResponse.PbModelIsInit.wp_proof CompactionResponse.PbModelIsNil.wp_proof CompactionResponse.wp_PbModelUnmarshal
    CompactionResponse.PbModelReset.wp_proof

/-- **`pbCompactRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbCompactRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbCompactRespC (GF := GF)) pbCompactRespO :=
  pbMarshalFailOk_of_total _ _ pbCompactRespC_codecOk_linked
    pbCompactRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem CompactionResponse.wp_PbModelAppendExact : CompactionResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  CompactionResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.CompactionResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbCompactRespC_exactOk_linked : PbExactOk (pbCompactRespC (GF := GF)) pbCompactRespO
    (fun c => (pbCompactRespC (GF := GF)).data.marshals ((pbCompactRespC (GF := GF)).data.modelOf c)) :=
  pbCompactRespC_exactOk CompactionResponse.wp_PbModelSize CompactionResponse.wp_PbModelSizeOwned CompactionResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbCompactRespC_codecOk_linked
#print axioms pbCompactRespC_ownedOk_linked
#print axioms pbCompactRespC_exactOk_linked
#print axioms pbCompactRespC_marshalFailOk_linked

end EtcdGrove
end Perennial

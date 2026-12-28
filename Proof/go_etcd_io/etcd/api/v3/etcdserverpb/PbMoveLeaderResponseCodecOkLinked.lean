/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.MoveLeaderResponse`, closed** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03):
`pbMoveLeaderRespC_codecOk` and `pbMoveLeaderRespC_ownedOk` (`PbMoveLeaderResponseCodecOk.lean`) applied to the proofs of
`MoveLeaderResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMoveLeaderResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderResponse__PbModelReset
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
theorem MoveLeaderResponse.wp_PbModelSize : MoveLeaderResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  MoveLeaderResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem MoveLeaderResponse.wp_PbModelSizeOwned : MoveLeaderResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  MoveLeaderResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem MoveLeaderResponse.wp_PbModelAppend : MoveLeaderResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  MoveLeaderResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem MoveLeaderResponse.wp_PbModelUnmarshal : MoveLeaderResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  MoveLeaderResponse.PbModelUnmarshal.wp_proof
    (MoveLeaderResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (MoveLeaderResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode))

theorem MoveLeaderResponse.wp_PbModelClone : MoveLeaderResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  MoveLeaderResponse.PbModelClone.wp_proof
    (MoveLeaderResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.MoveLeaderResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbMoveLeaderRespC_codecOk_linked : PbCodecOk (pbMoveLeaderRespC (GF := GF)) :=
  pbMoveLeaderRespC_codecOk MoveLeaderResponse.wp_PbModelSize MoveLeaderResponse.wp_PbModelAppend
    MoveLeaderResponse.PbModelIsInit.wp_proof MoveLeaderResponse.PbModelIsNil.wp_proof MoveLeaderResponse.wp_PbModelUnmarshal
    MoveLeaderResponse.wp_PbModelClone

/-- **`etcdserverpb.MoveLeaderResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbMoveLeaderRespC_ownedOk_linked : PbOwnedOk (pbMoveLeaderRespC (GF := GF)) pbMoveLeaderRespO :=
  pbMoveLeaderRespC_ownedOk MoveLeaderResponse.wp_PbModelSizeOwned MoveLeaderResponse.wp_PbModelAppend
    MoveLeaderResponse.PbModelIsInit.wp_proof MoveLeaderResponse.PbModelIsNil.wp_proof MoveLeaderResponse.wp_PbModelUnmarshal
    MoveLeaderResponse.PbModelReset.wp_proof

/-- **`pbMoveLeaderRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbMoveLeaderRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbMoveLeaderRespC (GF := GF)) pbMoveLeaderRespO :=
  pbMarshalFailOk_of_total _ _ pbMoveLeaderRespC_codecOk_linked
    pbMoveLeaderRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem MoveLeaderResponse.wp_PbModelAppendExact : MoveLeaderResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  MoveLeaderResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.MoveLeaderResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbMoveLeaderRespC_exactOk_linked : PbExactOk (pbMoveLeaderRespC (GF := GF)) pbMoveLeaderRespO
    (fun c => (pbMoveLeaderRespC (GF := GF)).data.marshals ((pbMoveLeaderRespC (GF := GF)).data.modelOf c)) :=
  pbMoveLeaderRespC_exactOk MoveLeaderResponse.wp_PbModelSize MoveLeaderResponse.wp_PbModelSizeOwned MoveLeaderResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbMoveLeaderRespC_codecOk_linked
#print axioms pbMoveLeaderRespC_ownedOk_linked
#print axioms pbMoveLeaderRespC_exactOk_linked
#print axioms pbMoveLeaderRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
